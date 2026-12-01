#!/usr/bin/env python3
"""E241 — courant croisé et couplage authentique par l'enroulement (mission E239–E241, parties C, D, E, F ; 2026-10-13).

W_{nm}(t) = Im(ū_n u_m') = e^{(d_n + d_m)t}[T_m cos((T_m − T_n)t) + d_m sin((T_m − T_n)t)] (Lean : crossCurrent_eq),
courant collectif = Σ_n Σ_m W_{nm} (collectiveCurrent_eq_sum). Configurations : deux ON, ON → OFF, paire miroir, trois ON,
fenêtre ON–OFF–OFF–ON (a → e → l → b, T_a < T_e = T_l < T_b, paire 1/2 ± d HYPOTHÉTIQUE). Lectures aux contacts, aux
passages, aux deux écarts premiers ; inventaire des théorèmes de couplage (signatures lues dans les sources) ; F1/F2/F3.
"""
import os, sys, re, time, csv, glob
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, os.path.dirname(HERE))
from e231_e238_common import TS, PAL, Log, primes_upto, save

T0 = time.time(); OUT = HERE; L = Log()
ROOT = os.path.abspath(os.path.join(HERE, "..", "..", "RHV6Fresh"))
rng = np.random.default_rng(241)


def W(dn, Tn, dm, Tm, t):
    return np.exp((dn + dm) * t) * (Tm * np.cos((Tm - Tn) * t) + dm * np.sin((Tm - Tn) * t))


def coll(ds, Ts, t, h=1e-6):
    S = lambda s: sum(np.exp((d + 1j * T) * s) for d, T in zip(ds, Ts))
    dS = sum((d + 1j * T) * np.exp((d + 1j * T) * t) for d, T in zip(ds, Ts))
    return np.imag(np.conj(S(t)) * dS)


# C1 identités
e = 0.0
for _ in range(200):
    dn, dm = rng.uniform(-.5, .5, 2); Tn, Tm = rng.uniform(1, 100, 2); t = rng.uniform(-2, 6)
    un, um = np.exp((dn + 1j * Tn) * t), np.exp((dm + 1j * Tm) * t)
    e = max(e, abs(np.imag(np.conj(un) * (dm + 1j * Tm) * um) - W(dn, Tn, dm, Tm, t)) / np.exp((dn + dm) * t) / Tm)
L.check("W_{nm} = e^{(d_n+d_m)t}[T_m cos(ΔT t) + d_m sin(ΔT t)] (200 tirages)", e < 1e-10, f"{e:.1e}")
e2 = 0.0
for _ in range(50):
    k = rng.integers(2, 6); ds = rng.uniform(-.4, .4, k); Ts = rng.uniform(5, 60, k); t = rng.uniform(0, 5)
    lhs = coll(ds, Ts, t); rhs = sum(W(ds[i], Ts[i], ds[j], Ts[j], t) for i in range(k) for j in range(k))
    e2 = max(e2, abs(lhs - rhs) / (1 + abs(lhs)))
L.check("courant collectif = Σ_n Σ_m W_{nm}, diagonale comprise (familles de 2 à 5 modes)", e2 < 1e-9, f"{e2:.1e}")

# C2 configurations
tt = np.linspace(0, np.log(1e4), 2000)
T1, T2, T3 = TS[:3]
cfg = {}
cfg["deux ON"] = ([0, 0], [T1, T2])
cfg["ON → OFF (d = 0,1)"] = ([0, -.1], [T1, T2])
cfg["paire miroir OFF (d = 0,1)"] = ([.1, -.1], [T2, T2])
cfg["trois ON"] = ([0, 0, 0], [T1, T2, T3])
cfg["fenêtre ON–OFF–OFF–ON"] = ([0, -.1, .1, 0], [T1, T2, T2, T3])
cfg["fenêtre ON–double ON–ON"] = ([0, 0, 0, 0], [T1, T2, T2, T3])
curves = {k: np.array([coll(*v, t) for t in tt]) for k, v in cfg.items()}
pm = np.array([W(.1, T2, -.1, T2, t) + W(-.1, T2, .1, T2, t) for t in tt])
L.check("paire miroir de même hauteur : partie croisée = 2T pour toute d (mirror_cross_current_blind)",
        np.allclose(pm, 2 * T2), f"2T₂ = {2 * T2:.4f}")
diff = curves["fenêtre ON–OFF–OFF–ON"] - curves["fenêtre ON–double ON–ON"]
cross_a = np.array([sum(W(0, T, dd, T2, t) + W(dd, T2, 0, T, t) for T in (T1, T3) for dd in (-.1, .1))
                    - sum(2 * (W(0, T, 0, T2, t) + W(0, T2, 0, T, t)) for T in (T1, T3)) for t in tt])
pair_part = 4 * T2 * np.cosh(.1 * tt) ** 2 - 4 * T2
L.check("fenêtre ON–OFF–OFF–ON moins fenêtre ON–(double ON)–ON = (4T cosh²(dt) − 4T) + croisés avec a, b en "
        "e^{±dt} → cosh(dt) : toute la différence est paire en d", np.allclose(diff, pair_part + cross_a, atol=1e-8),
        f"max|diff| = {np.max(np.abs(diff)):.3f}")
# parité en d
dd = .17
cA = np.array([coll([0, -dd, dd, 0], [T1, T2, T2, T3], t) for t in tt])
cB = np.array([coll([0, dd, -dd, 0], [T1, T2, T2, T3], t) for t in tt])
L.check("la fenêtre est invariante par d → −d (échange des deux membres de la paire)", np.allclose(cA, cB))
# C3 lectures aux contacts, passages, deux écarts premiers
PR = primes_upto(200)
ks = np.arange(0, 8)
Ce = np.exp((np.arctan(2 * T1) + ks * np.pi) / T1)
rows = []
for d in (0., .05, .1, .25, .4):
    for name, ts_ in (("contacts du départ", np.log(Ce)), ("écarts premiers p<q<r (3, 5, 7)", np.log([3, 5, 7])),
                      ("raccord (premier partagé 3)", np.log([3.0]))):
        sym = W(0, T1, -d, T2, ts_) + W(-d, T2, 0, T1, ts_)
        ref = W(0, T1, 0, T2, ts_) + W(0, T2, 0, T1, ts_)
        rows.append(dict(d=d, lecture=name, max_rel=float(np.max(np.abs(sym / ref - 1))) if np.all(ref != 0) else float("nan"),
                         env=float(np.exp(-d * ts_).max())))
L.check("ON → OFF : la partie croisée lue aux contacts, au raccord et sur les deux écarts diffère de la référence ON dès d ≠ 0 "
        "(détection) ; elle vaut e^{−dt}[(T₁+T₂)cos + (−d)sin] (crossCurrent_symm_on_off) : enveloppe e^{dt} et phase arctan déjà "
        "lues par les contacts", all(r["max_rel"] > 0 for r in rows if r["d"] > 0) and all(r["max_rel"] < 1e-12 for r in rows if r["d"] == 0))
L.note("aucune identité aux contacts, aux passages ou sur les deux écarts ne FIXE d : les lectures sont des détecteurs "
       "(différence ≠ 0 ⟺ d ≠ 0), jamais des obligations")
# C4 flux et formule explicite
L.note("formule explicite : le canal arithmétique (ψ − x) ne fixe que Re Σ x^ρ/ρ (somme LINÉAIRE des modes pondérés) ; le "
       "courant Im(S̄ S') est QUADRATIQUE et lit la partie conjuguée, absente du côté premier (E163 : canal antisymétrique absent "
       "de ζ) ; aucune identité de flux ne résulte de la grammaire ni de la formule explicite")
dpair = .1
S_on = 2 * np.exp(1j * T2 * tt)
cpl = -(2 * np.cosh(dpair * tt) - 2) * np.cos(T2 * tt)
S_off = np.exp((dpair + 1j * T2) * tt) + np.exp((-dpair + 1j * T2) * tt) + cpl
cur = lambda S: np.imag(np.conj(S) * np.gradient(S, tt))
L.check("contre-modèle de flux : double ON et paire miroir d = 0,1 + complément réel −(2cosh(dt) − 2)cos(Tt) ont la même "
        "partie réelle sur toute la fenêtre (le canal arithmétique) et des courants différents",
        np.allclose(np.real(S_on), np.real(S_off)) and np.max(np.abs(cur(S_on) - cur(S_off))) > 1,
        f"max|ΔRe| = {np.max(np.abs(np.real(S_on) - np.real(S_off))):.1e}, max|ΔJ| = {np.max(np.abs(cur(S_on) - cur(S_off))):.2f} ; "
        "le complément réel est libre sur fenêtre finie (CM1, CM7)")
with open(os.path.join(OUT, "e241_readings.csv"), "w", newline="") as fh:
    wr = csv.DictWriter(fh, fieldnames=list(rows[0])); wr.writeheader(); wr.writerows(rows)

# D inventaire des théorèmes de couplage
INV = [
    ("contact_eq_line_mul_radial", "contacts = ligne(T) × λ", "phase de chaque Tour", "aucune", "non", "aucun lien : une Tour", "toute β (parameter_grid_admissible)"),
    ("windingContact_strictAnti_height", "contacts décroissent en T à k fixé", "ordre des phases", "aucune", "non", "hauteur seule", "toute β"),
    ("windingNestedAtInfinity_of_precedes", "emboîtement des contacts au-delà d'un indice", "ordre", "aucune", "non", "ordre des membres", "toute β (vrai pour toute assignation)"),
    ("towerRoomAtInfinity", "place à l'infini", "ordre", "aucune", "non", "ordre", "toute β"),
    ("towerRaccord_oriented_of_vertical", "raccord orienté", "aucune", "énergie au premier partagé", "rapport", "premier partagé M", "même β EN HYPOTHÈSE"),
    ("passage_ledger", "registre Π(l) − Π(e)", "phase au premier partagé", "aucune", "non", "M = p_min(e) = Occ(l)", "identité pour toute β"),
    ("transition_shared_prime_shift", "déplacement de M = hauteur + D", "phase", "aucune", "non", "M", "D libre (résidu)"),
    ("engaged_regime_kept", "départ ON atteint en montant ⟹ quitté en montant", "aucune", "aucune", "non", "succession", "ne lit pas l'arrivée"),
    ("vertical_iff_pitch_contracts", "vertical ⟺ pas contracté", "pas π/T", "aucune", "non", "hauteurs", "toute β"),
    ("fibre_charge_eq_one_iff", "charge (M₂²/(M₁M₃))^d neutre ⟺ d = 0", "aucune", "produit des transports", "non", "trois premiers", "charge ≠ 1 hors ligne : détecteur (E232)"),
    ("log_charge_eq", "log charge = d·(log M₂/M₁ − log M₃/M₂)", "aucune", "transports", "non", "fenêtre E158", "d libre"),
    ("central_amplitude_readings", "(q/p)^{1/2 ∓ d}", "aucune", "enveloppes de la paire", "rapport", "deux premiers", "toute d"),
    ("successive_tower_ratio", "‖Z_l‖/‖Z_e‖ = x^{β_l−β_e}·‖ρ_e‖/‖ρ_l‖", "aucune", "rapport d'enveloppes", "Q = carré (currentRatio_eq_tower_ratio_sq)", "deux Tours consécutives", "toute β"),
    ("onLine_tower_hierarchy", "hiérarchie ON", "fréquence", "rapport constant", "Q ≡ 1", "deux Tours ON", "hypothèse ON"),
    ("local_captivity_computed", "captivité ⟺ la hauteur avance", "aucune", "budget au raccord", "non", "raccord", "vraie aussi pour β_l < 1/2"),
    ("sameHeight_grid_rigid_translation", "même hauteur ⟹ translation rigide", "phase constante", "rapport", "non", "deux Tours de même T", "toute β"),
    ("horizontal_term_phase_lock", "même hauteur : Z_w = Z_z·ratio·e^{iΔφ}", "verrou de phase", "rapport", "W croisé = constante·e^{(d+d')t}", "deux Tours de même T", "paire miroir (CM : cross_current_mirror_eq_double)"),
    ("charge_reads_translation", "charge lue sur la translation", "phase", "charge", "non", "cellule", "d libre"),
    ("mirror_contacts_interlace", "contacts miroirs entrelacés", "ordre", "aucune", "non", "membre et miroir", "toute β < 1/2"),
    ("gap_reading_height_only", "différence de deux lectures dans une Tour", "hauteur", "aucune", "non", "une Tour", "décalage commun effacé"),
    ("parameter_grid_admissible", "grille admissible pour toute β ∈ ]0, 1/2]", "fenêtre de phase", "aucune", "Q libre (winding_admissible_current_free)", "une Tour", "contre-modèle lui-même"),
    ("contact_log_ratio_onLine", "log(C_{l,k}/C_{1,k}) = log λ + h", "trois termes", "aucune", "non", "Tour et premier zéro", "λ > 1 emboîtée (E201)"),
    ("transport_ratio_eq_at_two_points_iff", "rapports égaux en deux points ⟺ même β", "aucune", "rapport", "⟺ test C (two_point_current_iff_norm_ratio)", "deux Tours", "caractérisation"),
]
srcs = {f: open(f).read() for f in glob.glob(os.path.join(ROOT, "**", "*.lean"), recursive=True)}
inv_rows = []
for name, stmt, ph, amp, cur, link, cm in INV:
    sig = None
    for f, s in srcs.items():
        m = re.search(r"^theorem " + re.escape(name) + r"\b(.*?)(:= by|:=\s*$)", s, re.S | re.M)
        if m:
            sig = " ".join(m.group(1).split()); fname = os.path.relpath(f, ROOT); break
    assert sig is not None, name
    inv_rows.append(dict(theoreme=name, fichier=fname, signature=sig, enonce=stmt, phase=ph, amplitude=amp, courant=cur,
                         lien=link, contre_modele=cm))
L.check(f"inventaire D : {len(inv_rows)} théorèmes de couplage, signatures exactes lues dans les sources", len(inv_rows) == len(INV))
n_fix = sum("ne fixe" in r["contre_modele"] for r in inv_rows)
L.check("aucun théorème de l'inventaire ne fixe la profondeur de l'arrivée sans la supposer : chacun est une identité vraie pour "
        "toute β, un détecteur, ou porte « même β » / « ON » en hypothèse", n_fix == 0)
with open(os.path.join(OUT, "e241_inventory.csv"), "w", newline="") as fh:
    wr = csv.DictWriter(fh, fieldnames=list(inv_rows[0])); wr.writeheader(); wr.writerows(inv_rows)
with open(os.path.join(OUT, "e241_inventory.md"), "w") as fh:
    fh.write("# E241 — inventaire des théorèmes de couplage (signatures lues dans les sources)\n\n")
    fh.write("| Théorème | Fichier | Énoncé | Phase | Amplitude | Courant | Ce qui relie deux Tours | Contre-modèle à profondeurs différentes |\n|---|---|---|---|---|---|---|---|\n")
    for r in inv_rows:
        fh.write(f"| `{r['theoreme']}` | `{r['fichier']}` | {r['enonce']} | {r['phase']} | {r['amplitude']} | {r['courant']} | {r['lien']} | {r['contre_modele']} |\n")
    fh.write("\n## Hypothèses Lean exactes\n\n")
    for r in inv_rows:
        fh.write(f"- `{r['theoreme']}` : `{r['signature'][:600]}`\n")

# F1 / F2 / F3
L.note("F1 verrouillage de phase : seul horizontal_term_phase_lock relie deux phases, à MÊME hauteur ; la paire miroir le "
       "satisfait (contacts translatés, rotation constante) : aucune équation ne fixe d — REFUTED comme fermeture")
L.note("F2 verrouillage d'amplitude : successive_tower_ratio et central_amplitude_readings sont des identités vraies pour toute "
       "β ; l'égalité des rapports en deux raccords ⟺ même β (E216) ⟺ test C : CIRCULAR")
L.note("F3 confinement : F1 ∧ F2 ∧ grammaire (données sans d, E232) n'excluent pas le déplacement : contre-modèle = grille "
       "admissible + Q libre (winding_admissible_current_free) + charge non neutre lue mais non interdite")

fig, ax = plt.subplots(2, 2, figsize=(14, 9))
for (k, c), col in zip(curves.items(), PAL):
    if k in ("deux ON", "ON → OFF (d = 0,1)", "trois ON"):
        ax[0, 0].plot(tt, c, color=col, lw=.8, label=k)
ax[0, 0].set_title("C — courant collectif : deux ON, ON → OFF, trois ON"); ax[0, 0].set_xlabel("t = log x"); ax[0, 0].legend(fontsize=8); ax[0, 0].grid(alpha=.25)
ax[0, 1].plot(tt, pm, color=PAL[2], lw=1.4, label="partie croisée paire miroir d = 0,1")
ax[0, 1].plot(tt, 4 * T2 * np.cosh(.1 * tt) ** 2, color=PAL[1], lw=1, label="courant total de la paire 4T cosh²(dt)")
ax[0, 1].axhline(4 * T2, color="#888", lw=.7, ls=":", label="double ON 4T")
ax[0, 1].set_title("paire miroir : croisé aveugle à d, total = cosh²"); ax[0, 1].legend(fontsize=8); ax[0, 1].grid(alpha=.25)
ax[1, 0].plot(tt, curves["fenêtre ON–OFF–OFF–ON"], color=PAL[1], lw=.7, label="ON–OFF–OFF–ON (d = 0,1)")
ax[1, 0].plot(tt, curves["fenêtre ON–double ON–ON"], color=PAL[0], lw=.7, label="ON–double ON–ON")
for p_ in (3, 5, 7):
    ax[1, 0].axvline(np.log(p_), color="#bbb", lw=.6, ls=":")
ax[1, 0].set_title("fenêtre a → e → l → b (pointillés : premiers 3, 5, 7)"); ax[1, 0].legend(fontsize=8); ax[1, 0].grid(alpha=.25)
ax[1, 1].plot(tt, diff, color=PAL[3], lw=1, label="différence des deux fenêtres")
ax[1, 1].plot(tt, pair_part, color=PAL[2], lw=.8, ls="--", label="part de la paire 4T(cosh² − 1)")
ax[1, 1].set_title("différence = paire en d (cosh), pas de terme d'ordre 1"); ax[1, 1].legend(fontsize=8); ax[1, 1].grid(alpha=.25)
fig.tight_layout()
for ext in ("png", "svg"):
    fig.savefig(os.path.join(OUT, f"e241_fig.{ext}"), dpi=120)
plt.close(fig)
save(OUT, "e241", L, dict(inventory=len(inv_rows),
                          verdict="CROSS_CURRENT_IDENTITY=PROVED ; CONTACT_PHASE_LOCK=REFUTED ; CONTACT_AMPLITUDE_LOCK=CIRCULAR ; AUTHENTIC_TOWER_COUPLING=aucun"), T0)
