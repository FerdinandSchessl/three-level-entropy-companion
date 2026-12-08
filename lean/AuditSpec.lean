import SechsEnde
import ListenWald
import MindesthoeheSechs
import SchleifeDyadisch
import FuenfKanten

/-! Expanded theorem statements and an example of distinct equal-energy populations. -/
namespace CompanionSpec

open Vierstern Vierstern.Pfad Vierklassen.Populationen Vierklassen.Entropie

theorem spec_populationen_ohne_sechs
    (P Q : Fin 3 → ℚ)
    (pp : 0 < P 2 ∧ P 2 < P 1 ∧ P 1 < P 0)
    (pq : 0 < Q 2 ∧ Q 2 < Q 1 ∧ Q 1 < Q 0)
    (mp : ∑ i : Fin 3, P i = 1)
    (mq : ∑ i : Fin 3, Q i = 1)
    (en : P 1 + 2 * P 2 = Q 1 + 2 * Q 2)
    (diff : P ≠ Q)
    (hs : (-∑ i : Fin 3, (P i : ℝ) * Real.log (P i)) = (-∑ i : Fin 3, (Q i : ℝ) * Real.log (Q i))) :
    ∃! r : Raw,
      (0 < r.t ∧ 0 < r.c ∧ r.c + r.t < r.v ∧ r.v + 2 * r.t < r.a) ∧
      (Nat.gcd (Nat.gcd r.a (r.v + 2 * r.t)) (Nat.gcd r.c r.t) = 1) ∧
      (dargestellt P Q r ∨ dargestellt Q P r) ∧
      (r.a ^ r.a * (r.v + 2 * r.t) ^ (r.v + 2 * r.t) * r.c ^ r.c =
       (r.a + r.t) ^ (r.a + r.t) * r.v ^ r.v * (r.c + r.t) ^ (r.c + r.t)) ∧
      ((∃ p q : ℕ, RankTwo r p q) → ¬(∀ e f : Endpoint, SameClass r e f → e = f)) :=
  SechsNetz.populationen_ohne_sechs pp pq mp mq en diff hs

theorem spec_ohne_sechsklassen
    (r : Raw) (p q : ℕ)
    (o : Ordered r) (pr : Primitive r) (ent : EqualProduct r) (rk : RankTwo r p q) :
    ¬(∀ e f : Endpoint, SameClass r e f → e = f) :=
  SechsNetz.ohne_sechsklassen o pr ent rk

theorem spec_lokale_hoehe
    (r : Raw) (p q : ℕ)
    (o : Ordered r) (pr : Primitive r) (ent : EqualProduct r) (rk : RankTwo r p q)
    (six : SechsNetz.Sechs r) :
    Nat.log 2 (r.a + r.t) ≤ 41 ∧ r.a + r.t < 2 ^ 42 :=
  SechsNetz.lokale_hoehe o pr ent rk six

theorem spec_untergrenze_sechs
    (r : Raw) (p q : ℕ)
    (o : Ordered r) (pr : Primitive r) (ent : EqualProduct r) (rk : RankTwo r p q)
    (six : SechsNetz.Sechs r) :
    4 ^ 1093 < r.a + r.t :=
  Sechs.Wieferich.untergrenze_sechs o pr ent rk six

theorem spec_wieferich_1093 : Nat.Prime 1093 ∧ 2 ^ 1092 % 1093 ^ 2 = 1 :=
  Sechs.Wieferich.referenz

theorem spec_listenwald :
    ListenWald.profile.length = 52 ∧
    (∀ x ∈ ListenWald.berechne.listen[3]!, x ∉ ListenWald.berechne.listen[6]!) ∧
    (∀ x ∈ ListenWald.berechne.listen[1]!, x ∉ ListenWald.berechne.listen[7]!) ∧
    (∀ x ∈ ListenWald.berechne.listen[2]!, x ∉ ListenWald.berechne.listen[5]!) ∧
    (∀ e ∈ ListenWald.berechne.einzeln, e.2.2.2.1 ≠ e.2.2.2.2) :=
  ⟨ListenWald.profilzahl, ListenWald.endurkunde⟩

theorem spec_schleife_dyadisch
    (r : Raw) (k : ℕ) (o : Ordered r) (pr : Primitive r)
    (hv : r.v = 2 * r.t) (hw : r.c + r.t = 2 ^ k * r.c) (hk : 2 ≤ k) :
    ¬EqualProduct r :=
  Sechs.Schleife.zwei_potenzen o pr hv hw hk

theorem spec_fuenf_kanten
    (F h n s D i j : ℕ) (U V U' V' t ku kv : ℤ)
    (fh : 3 ≤ F) (odd : Odd F) (hh : 3 ≤ h) (hs : h + s = n) (nh : h < n) (dn : n < 2 * h)
    (hD : D * F ^ s = h) (u0 : 0 < U) (v0 : 0 < V)
    (ratio : h * U = n * V) (stepU : U' = U + ku * t) (stepV : V' = V + kv * t)
    (eu : U' * (F : ℤ) ^ h = U * 2 ^ i) (ev : V' * (F : ℤ) ^ n = V * 2 ^ j)
    (nearU : U < 3 * U') (nearV : V < 3 * V')
    (cu : ku = 1 ∨ ku = -1 ∨ ku = 2 ∨ ku = -2)
    (cv : kv = 1 ∨ kv = -1 ∨ kv = 2 ∨ kv = -2)
    (one : ku = 1 ∨ ku = -1 ∨ kv = 1 ∨ kv = -1) : False :=
  Sechsklassen.FuenfLuecke.keine_zwei_kanten fh odd hh hs nh dn hD u0 v0 ratio stepU stepV eu ev
    nearU nearV cu cv one

def zeugeP : Zustand := ![(11 : ℚ) / 25, 9 / 25, 5 / 25]
def zeugeQ : Zustand := ![(12 : ℚ) / 25, 7 / 25, 6 / 25]
def zeugeR : Raw := ⟨11, 7, 5, 1⟩

theorem anti_vacuity_zeuge :
    passiv zeugeP ∧ passiv zeugeQ ∧ normiert1 zeugeP ∧ normiert1 zeugeQ ∧
    energie zeugeP = energie zeugeQ ∧ zeugeP ≠ zeugeQ ∧
    Ordered zeugeR ∧ Primitive zeugeR ∧ dargestellt zeugeP zeugeQ zeugeR := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change 0 < (5 : ℚ) / 25 ∧ (5 : ℚ) / 25 < 9 / 25 ∧ (9 : ℚ) / 25 < 11 / 25; norm_num
  · change 0 < (6 : ℚ) / 25 ∧ (6 : ℚ) / 25 < 7 / 25 ∧ (7 : ℚ) / 25 < 12 / 25; norm_num
  · unfold normiert1 zeugeP; simp [Fin.sum_univ_three]; norm_num
  · unfold normiert1 zeugeQ; simp [Fin.sum_univ_three]; norm_num
  · change (9 : ℚ) / 25 + 2 * (5 / 25) = 7 / 25 + 2 * (6 / 25); norm_num
  · intro h
    have h0 := congrFun h 0
    unfold zeugeP zeugeQ at h0
    norm_num at h0
  · unfold Ordered zeugeR w b; decide
  · unfold Primitive zeugeR b; decide
  · unfold dargestellt zeugeP zeugeQ zeugeR normiert links rechts masse
    constructor <;> (funext i; fin_cases i <;> norm_num)

#print axioms spec_populationen_ohne_sechs
#print axioms spec_ohne_sechsklassen
#print axioms spec_lokale_hoehe
#print axioms spec_untergrenze_sechs
#print axioms spec_wieferich_1093
#print axioms spec_listenwald
#print axioms spec_schleife_dyadisch
#print axioms spec_fuenf_kanten
#print axioms anti_vacuity_zeuge

end CompanionSpec
