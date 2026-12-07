"""Fetch the pinned MaxSAT Evaluation 2021 sample (instances.txt) without
downloading the archives: each archive is a zip served with byte ranges, so
the central directory and the pinned members are read remotely.

usage: python3 -I bench/maxsat/fetch.py [OUTDIR]   (default bench/maxsat/instances)

Writes OUTDIR/<track>/<family>/<instance>.wcnf, decompressed. The two
archives are 3.2 GB (unweighted) and 11.8 GB (weighted); the sample is
~190 MB. Each instance carries its own `c "sha1sum"` header line.
"""
import gzip, io, os, sys, urllib.request, zipfile

ARCHIVES = {
    "mse21_complete_unwt": "https://www.cs.helsinki.fi/group/coreo/mse2021/mse2021_benchmarks/mse21_complete_unwt.zip",
    "mse21_complete_wt": "https://www.cs.helsinki.fi/group/coreo/mse2021/mse2021_benchmarks/mse21_complete_wt.zip",
}
UA = {"User-Agent": "maxsat-bench-sampler"}


class HttpFile(io.RawIOBase):
    """A seekable read-only file over HTTP range requests."""

    def __init__(self, url):
        self.url = url
        req = urllib.request.Request(url, method="HEAD", headers=UA)
        with urllib.request.urlopen(req, timeout=60) as r:
            self.size = int(r.headers["Content-Length"])
        self.pos = 0

    def seekable(self):
        return True

    def readable(self):
        return True

    def tell(self):
        return self.pos

    def seek(self, off, whence=0):
        self.pos = {0: off, 1: self.pos + off, 2: self.size + off}[whence]
        return self.pos

    def readinto(self, b):
        n = min(len(b), self.size - self.pos)
        if n <= 0:
            return 0
        rng = {"Range": f"bytes={self.pos}-{self.pos + n - 1}", **UA}
        req = urllib.request.Request(self.url, headers=rng)
        with urllib.request.urlopen(req, timeout=300) as r:
            data = r.read()
        b[: len(data)] = data
        self.pos += len(data)
        return len(data)


def main():
    here = os.path.dirname(os.path.abspath(__file__))
    out = sys.argv[1] if len(sys.argv) > 1 else os.path.join(here, "instances")
    with open(os.path.join(here, "instances.txt")) as fh:
        members = [line.strip() for line in fh if line.strip() and not line.startswith("#")]
    by_archive = {}
    for m in members:
        by_archive.setdefault(m.split("/")[0], []).append(m)
    for archive, names in by_archive.items():
        z = zipfile.ZipFile(io.BufferedReader(HttpFile(ARCHIVES[archive]), buffer_size=1 << 20))
        for name in names:
            _, family, base = name.split("/", 2)
            dest = os.path.join(out, archive, family, base.removesuffix(".gz"))
            if os.path.exists(dest):
                continue
            os.makedirs(os.path.dirname(dest), exist_ok=True)
            with z.open(name) as src, gzip.GzipFile(fileobj=src) as gz, open(dest + ".part", "wb") as dst:
                while chunk := gz.read(1 << 20):
                    dst.write(chunk)
            os.replace(dest + ".part", dest)
            print("fetched", dest, file=sys.stderr)


if __name__ == "__main__":
    main()
