"""Generate symbolic vector plates for the authentic-transport audit.

The figures contain formulas and dependency status only; they do not encode
prime or zero samples.
"""
from pathlib import Path

OUT = Path(__file__).parent / "FIGURES"
OUT.mkdir(exist_ok=True)

def plate(name, title, lines, accent="#245b8a"):
    w, h = 1200, 700
    body = [f'<rect width="{w}" height="{h}" fill="#fbfcfe"/>',
            f'<rect x="34" y="28" width="1132" height="644" rx="18" fill="white" stroke="{accent}" stroke-width="3"/>',
            f'<text x="70" y="88" font-family="DejaVu Sans" font-size="30" font-weight="bold" fill="#17212b">{title}</text>']
    y = 145
    for text, kind in lines:
        if kind == "box":
            body.append(f'<rect x="75" y="{y-32}" width="1050" height="62" rx="10" fill="#eef5fb" stroke="{accent}"/>')
            body.append(f'<text x="98" y="{y+8}" font-family="DejaVu Sans" font-size="23" fill="#17212b">{text}</text>')
            y += 94
        elif kind == "arrow":
            body.append(f'<line x1="110" y1="{y-18}" x2="1080" y2="{y-18}" stroke="{accent}" stroke-width="3" marker-end="url(#{name}-arrow)"/>')
            y += 42
        else:
            body.append(f'<text x="92" y="{y}" font-family="DejaVu Sans" font-size="22" fill="#28343d">{text}</text>')
            y += 44
    defs = f'<defs><marker id="{name}-arrow" markerWidth="10" markerHeight="10" refX="8" refY="3" orient="auto"><path d="M0,0 L0,6 L9,3 z" fill="{accent}"/></marker></defs>'
    (OUT / f"{name}.svg").write_text("<svg xmlns=\"http://www.w3.org/2000/svg\" width=\"1200\" height=\"700\">" + defs + "".join(body) + "</svg>\n", encoding="utf-8")

plate("01_transitions", "01 — quatre transitions et porteur authentique", [
    ("p_n, p_(n+1)  →  s∈{−1,+1}, a=(s−s')/2, g=6k_cell−2a", "box"),
    ("1→1 : a=0     1→5 : a=+1     5→1 : a=−1     5→5 : a=0", "box"),
    ("Σa = (s_m−s_N)/2 : conservation orientée exacte", "box"),
    ("Les positions, k, poids et certificats de composité restent des données supplémentaires.", "text"),
    ("Statut : orientation prouvée ; transport radial à construire.", "text")])

plate("02_bridge", "02 — pont premiers / Tours", [
    ("premiers : r=log(p'/p)     →     portée S=r/v", "box"),
    ("zéro : v=π/T, u=atan(T/β)/T     →     log C_j=u+jv", "box"),
    ("η=(log q−u)/v−j, 0<η≤1 : coordonnée définie depuis la Tour", "box"),
    ("Le lien arithmétique indépendant vers u est encore l'obligation P4.", "text"),
    ("Statut : portée raccordée ; origine de phase non produite par les premiers.", "text")])

plate("03_radial", "03 — défaut radial J et limite ON", [
    ("D=u−F(v),  F(v)=(v/π) atan(2π/v),  J=T²D", "box"),
    ("J(β,T)=T[atan(T/β)−atan(2T)] ; J=0 ↔ β=1/2", "box"),
    ("T→∞ à β fixé ≠1/2 : D→0 mais J→1/2−β", "box"),
    ("Donc D petit n'est pas une cause d'ON ; une source de J doit être contrôlée.", "text"),
    ("Statut : caractérisation géométrique exacte ; conservation arithmétique ouverte.", "text")])

plate("04_mirror", "04 — miroir, unicité et hypothèse manquante", [
    ("M(e)=e, P(e,l), P(M(e),M(l)), sortie unique  ⇒  M(l)=l", "box"),
    ("Le lemme Lean exige l'admissibilité réfléchie P(M(e),M(l)).", "box"),
    ("Une fibre symétrique peut contenir {1/2−δ, 1/2+δ} sans point fixe.", "box"),
    ("Statut : point fixe conditionnel prouvé ; équivariance arithmétique à établir.", "text")])

plate("05_source", "05 — loi homogène contre loi avec source", [
    ("homogène : J_(n+1)=A_n J_n  ⇒  J_0=0 conserve J=0", "box"),
    ("affine : J_(n+1)=A_n J_n+b_n  ⇒  J_0=0 donne J_1=b_0", "box"),
    ("J_N=ΠA·J_0 + Σ_j (Π_(i>j)A_i)b_j", "box"),
    ("Question causale : les données premières imposent-elles b_n=0 ?", "text"),
    ("Statut : interface Lean prouvée ; source authentique inconnue.", "text")])

plate("06_reconstruction", "06 — signal fixé et sélection ON", [
    ("S(Z')=S(Z) + injectivité de la classe admissible  ⇒  Z'=Z", "box"),
    ("Cela interdit une modification à signal identique.", "box"),
    ("Cela ne sélectionne pas la partie réelle du spectre authentique.", "box"),
    ("Statut : unicité globale ≠ détermination locale ≠ ON.", "text")])

plate("07_domains", "07 — séparation analytique des canaux", [
    ("H=D15−D51 : Abel + Σa bornée  ⇒  holomorphie papier dans Re z>0", "box"),
    ("Q=Σ_p Σ_(k≥2) log(p)p^(−kz) : convergence normale dans Re z>1/2", "box"),
    ("Commun : série première absolue seulement dans Re z>1 ; verrou restant", "box"),
    ("Statut : T1/T2 démontrés sur papier ; formalisation analytique à poursuivre.", "text")])

plate("08_delivery", "08 — bilan causal et obligations", [
    ("PROUVÉ : G4 orienté, miroir conditionnel, Z1 fini, interfaces de transport", "box"),
    ("RÉDUIT : le défaut radial doit venir d'une source b(Q) ou d'une non-équivariance", "box"),
    ("OUVERT : source commune, phase u, projection infinie, couverture exhaustive", "box"),
    ("TERMINAL : authentic_engaged_cascade_forbids_insertion reste non fermé", "box"),
    ("Aucune conclusion RH n'est publiée par ces figures.", "text")])
