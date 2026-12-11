#!/usr/bin/env python3
"""M21 H2 amendment-1 generator: native/h2_ntru864_u.jazz.
Same operations, same order, same table entries as native/h2_ntru864.jazz, but
every radix-2/radix-3 layer of poly_ntt and poly_invntt is unrolled into block
calls with a constant base offset and constant zeta-table indices (the structure
of the NTRU+768 Jasmin ref). Stage 1, the final inverse stage and basemul are
copied unchanged."""
from pathlib import Path
here = Path(__file__).resolve().parent
src = (here / "native/h2_ntru864.jazz").read_text()
L = src.split("\n")
def cut(start_pat, end_pat="}"):
    s = next(i for i, l in enumerate(L) if l.startswith(start_pat))
    e = next(i for i in range(s + 1, len(L)) if L[i] == end_pat)
    return s, e
head = "\n".join(L[:next(i for i,l in enumerate(L) if l.startswith("fn _poly_ntt"))])
ns, ne = cut("fn _poly_ntt"); is_, ie = cut("fn _poly_invntt")
ntt = L[ns:ne+1]; inv = L[is_:ie+1]
tail = "\n".join(L[ie+1:])
# stage 1 (forward) and final loop (inverse) are kept verbatim
st1_s = next(i for i,l in enumerate(ntt) if l.strip()=="i = 0;")
st1_e = next(i for i in range(st1_s, len(ntt)) if ntt[i].strip()=="step = N / 6;")
stage1 = "\n".join(ntt[st1_s:st1_e])
fin_s = max(i for i,l in enumerate(inv) if l.strip()=="i = 0;")
final = "\n".join(inv[fin_s:len(inv)-2])

def fwd_r2(s): return f'''
inline fn __fwd_r2_{s}(reg mut ptr u16[N] rp, reg u64 base, reg u16 zeta) -> reg ptr u16[N]
{{
  reg u64 i stop j;
  reg u16 t a0 a1 x;
  i = base;
  stop = base;
  stop += {s};
  while (i < stop) {{
    j = i;
    j += {s};
    a1 = rp[j];
    t = __fqmul(zeta, a1);
    a0 = rp[i];
    x = a0;
    x -= t;
    x = __barrett_reduce(x);
    j = i;
    j += {s};
    rp[j] = x;
    x = a0;
    x += t;
    x = __barrett_reduce(x);
    rp[i] = x;
    i += 1;
  }}
  return rp;
}}'''
def fwd_r3(s): return f'''
inline fn __fwd_r3_{s}(reg mut ptr u16[N] rp, reg u64 base, reg u16 zeta0 zeta1) -> reg ptr u16[N]
{{
  reg u64 i stop j;
  stack u16 s_zeta0 s_zeta1;
  reg u16 t0 t1 t2 a0 a1 a2 x;
  s_zeta0 = zeta0;
  s_zeta1 = zeta1;
  i = base;
  stop = base;
  stop += {s};
  while (i < stop) {{
    j = i;
    j += {s};
    a1 = rp[j];
    zeta0 = s_zeta0;
    t0 = __fqmul(zeta0, a1);
    j = i;
    j += {2*s};
    a2 = rp[j];
    zeta1 = s_zeta1;
    t1 = __fqmul(zeta1, a2);
    x = t0;
    x -= t1;
    t2 = __fqmul(OMEGA, x);
    a0 = rp[i];
    x = a0;
    x -= t0;
    x -= t2;
    x = __barrett_reduce(x);
    j = i;
    j += {2*s};
    rp[j] = x;
    x = a0;
    x -= t1;
    x += t2;
    x = __barrett_reduce(x);
    j = i;
    j += {s};
    rp[j] = x;
    x = a0;
    x += t0;
    x += t1;
    x = __barrett_reduce(x);
    rp[i] = x;
    i += 1;
  }}
  return rp;
}}'''
def inv_r2(s): return f'''
inline fn __inv_r2_{s}(reg mut ptr u16[N] rp, reg u64 base, reg u16 zeta) -> reg ptr u16[N]
{{
  reg u64 i stop j;
  reg u16 t a0 x;
  i = base;
  stop = base;
  stop += {s};
  while (i < stop) {{
    j = i;
    j += {s};
    t = rp[j];
    a0 = rp[i];
    x = t;
    x -= a0;
    x = __fqmul(zeta, x);
    j = i;
    j += {s};
    rp[j] = x;
    x = a0;
    x += t;
    x = __barrett_reduce(x);
    rp[i] = x;
    i += 1;
  }}
  return rp;
}}'''
def inv_r3(s): return f'''
inline fn __inv_r3_{s}(reg mut ptr u16[N] rp, reg u64 base, reg u16 zeta0 zeta1) -> reg ptr u16[N]
{{
  reg u64 i stop j;
  stack u16 s_zeta0 s_zeta1;
  reg u16 t0 t1 t2 a0 a1 a2 x;
  s_zeta0 = zeta0;
  s_zeta1 = zeta1;
  i = base;
  stop = base;
  stop += {s};
  while (i < stop) {{
    a0 = rp[i];
    j = i;
    j += {s};
    a1 = rp[j];
    j = i;
    j += {2*s};
    a2 = rp[j];
    x = a1;
    x -= a0;
    t0 = __fqmul(OMEGA, x);
    x = a2;
    x -= a0;
    x += t0;
    zeta0 = s_zeta0;
    t1 = __fqmul(zeta0, x);
    x = a2;
    x -= a1;
    x -= t0;
    zeta1 = s_zeta1;
    t2 = __fqmul(zeta1, x);
    x = a0;
    x += a1;
    x += a2;
    x = __barrett_reduce(x);
    rp[i] = x;
    j = i;
    j += {s};
    rp[j] = t1;
    j = i;
    j += {2*s};
    rp[j] = t2;
    i += 1;
  }}
  return rp;
}}'''
F_R3 = [(144, 2), (48, 6)]; F_R2 = [(24, 18), (12, 36), (6, 72), (3, 144)]
I_R2 = [(3, 287), (6, 143), (12, 71), (24, 35)]; I_R3 = [(48, 17), (144, 5)]
blocks = [fwd_r3(s) for s,_ in F_R3] + [fwd_r2(s) for s,_ in F_R2] + [inv_r2(s) for s,_ in I_R2] + [inv_r3(s) for s,_ in I_R3]
layers = []
def layer(name, calls, regs):
    return "\n".join([f"fn {name}(reg mut ptr u16[N] rp) -> reg ptr u16[N]", "{", "  reg u64 base;",
                      "  reg ptr u16[288] zetasp;", f"  reg u16 {regs};"] + calls + ["  return rp;", "}"])
for s, k0 in F_R3:
    layers.append(layer(f"_fwd_r3_layer_{s}", [f"  zetasp = ZETAS; zeta0 = zetasp[{k0+2*b}]; zeta1 = zetasp[{k0+2*b+1}]; base = {3*s*b}; rp = __fwd_r3_{s}(rp, base, zeta0, zeta1);" for b in range(864 // (3 * s))], "zeta0 zeta1"))
for s, k0 in F_R2:
    layers.append(layer(f"_fwd_r2_layer_{s}", [f"  zetasp = ZETAS; zeta = zetasp[{k0+b}]; base = {2*s*b}; rp = __fwd_r2_{s}(rp, base, zeta);" for b in range(864 // (2 * s))], "zeta"))
for s, kinv in I_R2:
    layers.append(layer(f"_inv_r2_layer_{s}", [f"  zetasp = ZETAS; zeta = zetasp[{kinv-b}]; base = {2*s*b}; rp = __inv_r2_{s}(rp, base, zeta);" for b in range(864 // (2 * s))], "zeta"))
for s, kinv in I_R3:
    layers.append(layer(f"_inv_r3_layer_{s}", [f"  zetasp = ZETAS; zeta1 = zetasp[{kinv-2*b}]; zeta0 = zetasp[{kinv-2*b-1}]; base = {3*s*b}; rp = __inv_r3_{s}(rp, base, zeta0, zeta1);" for b in range(864 // (3 * s))], "zeta0 zeta1"))
fwd = ["fn _poly_ntt(reg mut ptr u16[N] rp) -> reg ptr u16[N]", "{",
       "  reg u64 k i;", "  reg ptr u16[288] zetasp;", "  reg u16 zeta t a0 a1 x;",
       "  zetasp = ZETAS;", "  k = 1;", "  zeta = zetasp[k];", "  k += 1;", stage1]
fwd += [f"  rp = _fwd_r3_layer_{s}(rp);" for s, _ in F_R3] + [f"  rp = _fwd_r2_layer_{s}(rp);" for s, _ in F_R2]
fwd += ["  return rp;", "}"]
inv = ["fn _poly_invntt(reg mut ptr u16[N] rp) -> reg ptr u16[N]", "{",
       "  reg u64 i;", "  reg u16 t0 t1 a0 a1 x;"]
inv += [f"  rp = _inv_r2_layer_{s}(rp);" for s, _ in I_R2] + [f"  rp = _inv_r3_layer_{s}(rp);" for s, _ in I_R3]
inv += [final, "  return rp;", "}"]
hdr = head.replace("/* M21 H2 research adapter:", "/* M21 H2 research adapter (amendment 1, generated by gen_unrolled.py; layers unrolled):", 1)
(here / "native/h2_ntru864_u.jazz").write_text(hdr + "\n" + "\n".join(blocks) + "\n\n" + "\n\n".join(layers) + "\n\n" + "\n".join(fwd) + "\n\n" + "\n".join(inv) + "\n" + tail)
print("ok")
