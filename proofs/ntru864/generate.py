#!/usr/bin/env python3
"""M21 H2 generator: concrete layer-proof instances from templates/*.ec.in.
Forward table offsets follow the C reference: k = 1 at entry, stage 1 uses
zetas[1], each radix-3 block uses two entries, each radix-2 block one."""
from pathlib import Path
here = Path(__file__).resolve().parent
R3 = [(144, 2), (48, 6)]           # (step, k0)
R2 = [(24, 18), (12, 36), (6, 72), (3, 144)]
def inst(tpl, out, **kv):
    t = (here / "templates" / tpl).read_text()
    for k, v in kv.items():
        t = t.replace("@" + k + "@", str(v))
    assert "@" not in t.replace("@<", ""), out
    (here / "proofs/generated" / out).write_text(t)
    return out
made = []
for s, k0 in R3:
    cnt = 864 // (3 * s)
    made.append(inst("r3layer.ec.in", f"H2FwdR3_{s}.ec", S=s, S3=3 * s, CNT=cnt, K0=k0, KEND=k0 + 2 * cnt))
if (here / "templates/r2layer.ec.in").exists():
    for s, k0 in R2:
        cnt = 864 // (2 * s)
        made.append(inst("r2layer.ec.in", f"H2FwdR2_{s}.ec", S=s, S2=2 * s, CNT=cnt, K0=k0, KEND=k0 + cnt))
IR2 = [(3, 287), (6, 143), (12, 71), (24, 35)]   # inverse: (step, first k), k descends
if (here / "templates/ir2layer.ec.in").exists():
    for s, kinv in IR2:
        cnt = 864 // (2 * s)
        made.append(inst("ir2layer.ec.in", f"H2InvR2_{s}.ec", S=s, S2=2 * s, CNT=cnt, KINV=kinv, KEND=kinv - cnt))
IR3 = [(48, 17), (144, 5)]   # inverse radix-3: (step, first k), two entries per block, descending
if (here / "templates/ir3layer.ec.in").exists():
    for s, kinv in IR3:
        cnt = 864 // (3 * s)
        made.append(inst("ir3layer.ec.in", f"H2InvR3_{s}.ec", S=s, S3=3 * s, CNT=cnt, KINV=kinv, KEND=kinv - 2 * cnt))
print(" ".join(made))
