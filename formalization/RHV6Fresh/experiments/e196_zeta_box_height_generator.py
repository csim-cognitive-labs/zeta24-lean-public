#!/usr/bin/env python3
"""E196 : generateur du certificat de comptage a une hauteur H quelconque (consolidation des coupures 22 et 28).

Usage : python3 e196_zeta_box_height_generator.py H K [NMAX]
  H : hauteur du bord superieur des rectangles B1 = [1/4,2]x[-1,H], B2 = [3/4,2]x[-1,H] ;
  K : nombre de zeros attendu dans B1 (enroulement 4K quarts de tour), zero dans B2.

Reprend mot pour mot la methode de E192 (meme moteur, memes lemmes Lean de Terminal/ZetaBoxGeneric.lean et
Terminal/ZetaBoxNumeric.lean) en changeant seulement la hauteur, le repertoire de sortie (Terminal/ZetaBoxH/) et
l'espace de noms (RHV6Fresh.ZB.Cert.HH, qui voit les briques communes de RHV6Fresh.ZB.Cert). Toutes les constantes sont
re-verifiees par Lean ; rien n'est admis.
"""
import sys, os

HERE = os.path.dirname(os.path.abspath(__file__))
H = int(sys.argv[1])
K = int(sys.argv[2])
NMAXH = int(sys.argv[3]) if len(sys.argv) > 3 else 50
src = open(os.path.join(HERE, "e192_zeta_box_certificate_generator.py")).read()
Hs = str(H)
rep = [
    ('OUTDIR = os.path.join(HERE, "..", "RHV6Fresh", "Terminal", "ZetaBox")',
     'OUTDIR = os.path.join(HERE, "..", "RHV6Fresh", "Terminal", "ZetaBox%s")' % Hs),
    ("RHV6Fresh.Terminal.ZetaBox.", "RHV6Fresh.Terminal.ZetaBox%s." % Hs),
    ("namespace Cert\n", "namespace Cert\nnamespace H%s\n" % Hs),
    ('FOOTER = """\nend Cert', 'FOOTER = """\nend H%s\nend Cert' % Hs),
    ("RHV6Fresh.ZB.Cert.zeta_box_certificate", "RHV6Fresh.ZB.Cert.H%s.zeta_box_certificate" % Hs),
    ("F(15)", "F(%s)" % Hs),
    ("(15:ℝ)", "(%s:ℝ)" % Hs),
    ("((15 : ℝ) : ℂ)", "((%s : ℝ) : ℂ)" % Hs),
    ("u1_right 15", "u1_right %s" % Hs),
    ("_{nR} 15 ", "_{nR} %s " % Hs),
    ("u1_left _ 15 ", "u1_left _ %s " % Hs),
    ("_{nL} 15 ", "_{nL} %s " % Hs),
    ('("-1", "15")', '("-1", "%s")' % Hs),
    ("[−1, 15]", "[−1, %s]" % Hs),
    ('("b1", F(1, 4), "1/4", Sigma(1, 4, "(1/4:ℝ)"), 4)', '("b1", F(1, 4), "1/4", Sigma(1, 4, "(1/4:ℝ)"), %d)' % (4 * K)),
    ("(((2 : ℝ) : ℂ) + ((%s : ℝ) : ℂ) * I) = 1 ∧" % Hs, "(((2 : ℝ) : ℂ) + ((%s : ℝ) : ℂ) * I) = %d ∧" % (Hs, K)),
    ("enroulement un de", "enroulement %d de" % K),
    ("    rw [hz4, I_zpow_congr (-5) (-1) (-1) (by norm_num)]",
     "    rw [hz4]\n    try rw [I_zpow_congr (-5) (-1) (-1) (by norm_num)]"),
]
for a, b in rep:
    assert a in src, a
    src = src.replace(a, b)
if NMAXH > 50:
    extra = tuple(n for n in (60, 80, 100, 120, 150, 200, 250, 300) if n <= NMAXH)
    src = src.replace("NLIST = (5, 10, 15, 20, 30, 40, 50)", "NLIST = (5, 10, 15, 20, 30, 40, 50) + %r" % (extra,))
    src = src.replace("NMAX = 50\n", "NMAX = %d\n" % NMAXH)
# u1_top local a la hauteur H (le lemme commun est ecrit a la hauteur 15)
src = src.replace('emit_logs(NMAX) + emit_pows()',
                  'emit_logs(NMAX) + emit_pows() + U1TOP')
src = src.replace("\nNMAX = ", '''
U1TOP = """
lemma u1_top (x : ℝ) : 0 < (I ^ (-3 : ℤ) * (1 - ((x : ℂ) + ((%s : ℝ) : ℂ) * I))).re := by
  rw [I_zpow_eq (-3) (-1) 1 (by norm_num), pow_one]; simp
"""
NMAX = ''' % Hs, 1)
# assemblage final : field_simp/ring pour K
if K != 1:
    src = src.replace("""    field_simp
    push_cast
    ring""", """    field_simp
    push_cast
    ring""")
# decoupage des cotes en fichiers de CH morceaux (compilation separee, memoire bornee)
CH = int(os.environ.get("E196_CHUNK", "20"))
a = src.index("def emit_side(")
b = src.index("SIDE_ENDS = {}")
fn = src[a:b]
patches = [
    ('key = (N, u, z % 4)', 'key = (N, u, z % 4, k // CH)'),
    ('nm = "bv_%s_%s_%d_%d" % (tag, ident(u), z % 4, N)', 'nm = "bv_%s_%s_%d_%d_c%d" % (tag, ident(u), z % 4, N, k // CH)'),
    ('out.append(txt)', 'out.append((k // CH, txt))'),
    ('out.append(emit_rb(rbn, N, p["sig"], p["W"]))', 'out.append((k // CH, emit_rb(rbn, N, p["sig"], p["W"])))'),
    ('out.append(pc)', 'out.append((k // CH, pc))'),
    ('out.append(f"""\ndef', 'out.append((-1, f"""\ndef'),
    ('out.append(f"""\ntheorem side_', 'out.append((-1, f"""\ntheorem side_'),
    ('zL_{tag}.getD k 0\n""")', 'zL_{tag}.getD k 0\n"""))'),
    ('  exact h\n""")', '  exact h\n"""))'),
    ('return "".join(out), dict(', 'return out, dict('),
]
for x, y in patches:
    assert x in fn, x
    fn = fn.replace(x, y)
src = src[:a] + fn + src[b:]
w = src.index("def write_side_file(")
w2 = src.index("HTL = (")
src = src[:w] + '''def write_side_file(sd, pieces, tag, title):
    CUR_TAG[0] = tag
    for k in [k for k in USED_TRIG if k[0] not in HTL]:
        del USED_TRIG[k]
    before = set(USED_TRIG.keys())
    out, info = emit_side(sd, pieces, tag)
    new = [k for k in USED_TRIG.keys() if k not in before and k[0] not in HTL]
    base = "import RHV6Fresh.Terminal.ZetaBox%s.Base" % HS
    TCH = 300
    parts = [new[i:i + TCH] for i in range(0, len(new), TCH)] or [[]]
    for j, part in enumerate(parts):
        open(os.path.join(OUTDIR, "Side_%s_trig%d.lean" % (tag, j)), "w").write(
            HEADER.format(imports=base, title=title + ", angles %d" % j) + emit_trig(part) + FOOTER)
    trigimps = "\\n".join("import RHV6Fresh.Terminal.ZetaBox%s.Side_%s_trig%d" % (HS, tag, j) for j in range(len(parts)))
    chunks = sorted(set(c for c, _ in out if c >= 0))
    for c in chunks:
        body = "".join(t for c2, t in out if c2 == c)
        open(os.path.join(OUTDIR, "Side_%s_c%d.lean" % (tag, c)), "w").write(
            HEADER.format(imports=trigimps,
                          title=title + ", morceaux %d" % c) + body + FOOTER)
    imps = "\\n".join("import RHV6Fresh.Terminal.ZetaBox%s.Side_%s_c%d" % (HS, tag, c) for c in chunks)
    body = "".join(t for c2, t in out if c2 < 0)
    open(os.path.join(OUTDIR, "Side_%s.lean" % tag), "w").write(HEADER.format(imports=imps, title=title) + body + FOOTER)
    return info


''' + src[w2:]
src = src.replace("HTL = (", "HS = %r\nCH = %d\nHTL = (" % (Hs, CH), 1)
# cotes a beaucoup de morceaux : profondeur de recursion (interval_cases, decide sur la liste des abscisses)
src = src.replace("theorem side_{tag} :", "set_option maxRecDepth 100000 in\ntheorem side_{tag} :")
src = src.replace("theorem nz_{tag} :", "set_option maxRecDepth 100000 in\ntheorem nz_{tag} :")
exec(compile(src, "e192@H%s" % Hs, "exec"), {"__name__": "__main__", "__file__": os.path.join(HERE, "e192_zeta_box_certificate_generator.py")})
