#!/usr/bin/env python3
"""Serve the exported Verso book and reload when its files change."""

import argparse
from hashlib import blake2b
from http.server import SimpleHTTPRequestHandler, ThreadingHTTPServer
from io import BytesIO
from pathlib import Path
from stat import S_ISREG
from time import monotonic
from urllib.parse import urlsplit


SITE = Path(__file__).resolve().parent.parent / "_out" / "html-multi"
REVISION_PATH = "/__preview_revision"
RELOAD_SCRIPT = """
<script>
(() => {
  const revision = "%s";
  async function checkRevision() {
    try {
      const response = await fetch("%s", { cache: "no-store" });
      if (response.ok && (await response.text()) !== revision) {
        location.reload();
        return;
      }
    } catch {
      // Retry when the preview server is reachable again.
    }
    setTimeout(checkRevision, 1000);
  }
  setTimeout(checkRevision, 1000);
})();
</script>
"""


def export_revision(site):
    revision = blake2b(digest_size=16)
    for path in sorted(site.rglob("*")):
        try:
            info = path.stat()
        except FileNotFoundError:
            # Verso may replace a file while the directory is being scanned.
            continue
        if S_ISREG(info.st_mode):
            file_state = (
                path.relative_to(site).as_posix(), info.st_mtime_ns,
                info.st_ctime_ns, info.st_size, info.st_ino,
            )
            revision.update(repr(file_state).encode())
    return revision.hexdigest()


class PreviewServer(ThreadingHTTPServer):
    def __init__(self, address, site):
        self.site = site
        self.observed_revision = self.revision = export_revision(site)
        self.next_scan = 0
        self.changed_at = None
        super().__init__(address, PreviewHandler)

    def service_actions(self):
        now = monotonic()
        if now < self.next_scan:
            return
        self.next_scan = now + 0.5
        observed = export_revision(self.site)
        if observed != self.observed_revision:
            self.observed_revision = observed
            self.changed_at = now
        elif self.changed_at is not None and now - self.changed_at >= 1:
            # Let Verso finish writing a batch of exported files before reloading.
            self.revision = observed
            self.changed_at = None


class PreviewHandler(SimpleHTTPRequestHandler):
    def __init__(self, request, client_address, server):
        super().__init__(request, client_address, server, directory=server.site)

    def send_head(self):
        request_path = urlsplit(self.path).path
        revision = self.server.revision
        if request_path == REVISION_PATH:
            return self.send_content(revision.encode(), "text/plain")

        path = Path(self.translate_path(request_path))
        if request_path.endswith("/") and path.is_dir():
            path = path / "index.html"
        if path.suffix == ".html":
            try:
                html = path.read_bytes()
            except OSError:
                return super().send_head()
            before, closing, after = html.rpartition(b"</body>")
            script = (RELOAD_SCRIPT % (revision, REVISION_PATH)).encode()
            content = before + script + closing + after if closing else html + script
            return self.send_content(content, "text/html; charset=utf-8")
        return super().send_head()

    def send_content(self, content, content_type):
        self.send_response(200)
        self.send_header("Content-Type", content_type)
        self.send_header("Content-Length", str(len(content)))
        self.end_headers()
        return BytesIO(content)

    def end_headers(self):
        self.send_header("Cache-Control", "no-store")
        super().end_headers()

    def log_message(self, format, *args):
        if getattr(self, "path", None) != REVISION_PATH:
            super().log_message(format, *args)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--port", type=int, default=8001)
    args = parser.parse_args()

    try:
        server = PreviewServer(("127.0.0.1", args.port), SITE)
    except OSError as error:
        parser.exit(1, f"Cannot start the preview on port {args.port}: {error}\n")

    with server:
        print(f"Book preview at http://127.0.0.1:{server.server_port}/", flush=True)
        if not (SITE / "index.html").is_file():
            print("Run `lake --quiet exe generate-book` to create the first export.", flush=True)
        try:
            server.serve_forever()
        except KeyboardInterrupt:
            pass


if __name__ == "__main__":
    main()
