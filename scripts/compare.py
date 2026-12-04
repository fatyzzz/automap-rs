"""Compare a Python and a Rust `automap chain` output directory.

  python3 compare.py <python out> <rust out>

Prints, per step: rows per remap (Python / Rust / identical), score vs the
official pack per C/F/M, and mod refs accepted / flagged / wrong.
"""
import glob
import gzip
import json
import os
import sys


def rows(p):
    with gzip.open(p, "rt", encoding="utf-8") as f:
        return set(f.read().splitlines())


def main(py, rs):
    rp, rr = (json.load(open(os.path.join(d, "chain-report.json"))) for d in (py, rs))
    for a, b in zip(rp, rr):
        print("== %s %s" % (a["chain"], a["step"]))
        y = a["step"].split("->")[1]
        pa = os.path.join(py, a["chain"], y + "-auto1", "remap")
        pb = os.path.join(rs, b["chain"], y + "-auto1", "remap")
        for f in sorted(glob.glob(os.path.join(pa, "*.tsv.gz"))):
            x, z = rows(f), rows(os.path.join(pb, os.path.basename(f)))
            print("  %-36s rows py %7d rs %7d same %7d (py only %d, rs only %d)" % (
                os.path.basename(f)[:-7], len(x), len(z), len(x & z), len(x - z), len(z - x)))
        for s in sorted(a["score"]):
            sa, sb = a["score"][s], b["score"].get(s, {})
            print("  %-22s " % s + "  ".join("%s P %.4f/%.4f R %.4f/%.4f" % (
                k, sa[k]["precision"], sb[k]["precision"], sa[k]["recall"], sb[k]["recall"]) for k in ("C", "F", "M")) + "  (py/rs)")
        for side, r in (("py", a), ("rs", b)):
            t = {k: sum(m.get(k, 0) for m in r["mods"]) for k in ("accepted", "flagged", "wrong", "ok", "false_flag")}
            print("  mods %s: %d mods, accepted %d flagged %d (false flags %d) ok %d wrong %d" % (
                side, len(r["mods"]), t["accepted"], t["flagged"], t["false_flag"], t["ok"], t["wrong"]))
        da = {m["mod"]: (m.get("accepted", 0), m.get("flagged", 0)) for m in a["mods"]}
        db = {m["mod"]: (m.get("accepted", 0), m.get("flagged", 0)) for m in b["mods"]}
        diff = {k: (da.get(k), db.get(k)) for k in set(da) | set(db) if da.get(k) != db.get(k)}
        if diff:
            print("  mods that differ (py, rs):", diff)
        print("  seconds py %s rs %s" % (a["seconds"], b["seconds"]))


if __name__ == "__main__":
    main(*sys.argv[1:3])
