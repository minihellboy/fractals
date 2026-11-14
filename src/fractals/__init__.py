"""Local tools for exploring IFS with memory."""
from __future__ import annotations


def main() -> None:
    import argparse
    from http.server import SimpleHTTPRequestHandler, ThreadingHTTPServer
    from functools import partial
    from pathlib import Path

    parser = argparse.ArgumentParser(description="IFS Memory Lab — local mathematical observatory")
    parser.add_argument("command", choices=["serve"], nargs="?", default="serve")
    parser.add_argument("--port", type=int, default=8080)
    parser.add_argument("--host", default="127.0.0.1", help="Bind address (loopback by default)")
    args = parser.parse_args()
    directory = Path(__file__).resolve().parents[2] / "memory-lab"
    handler = partial(SimpleHTTPRequestHandler, directory=str(directory))
    with ThreadingHTTPServer((args.host, args.port), handler) as server:
        print(f"MEMORY — http://{args.host}:{args.port}", flush=True)
        print("Serving only local files. Press Ctrl+C to stop.", flush=True)
        try:
            server.serve_forever()
        except KeyboardInterrupt:
            pass
