import SechsUnterHoehe
import SechsGitter
import SchrittHoehe
import RationalePopulationen

/-! Exclusion of six distinct classes for primitive raw counts and rational populations. -/
namespace SechsNetz
open Vierstern Vierstern.Pfad Vierklassen.Populationen Vierklassen.Entropie

theorem lokale_hoehe {r : Raw} {p q : ℕ} (o : Ordered r) (pr : Primitive r)
    (ent : EqualProduct r) (rk : RankTwo r p q) (six : Sechs r) :
    Nat.log 2 (A r)≤41 ∧ A r<2^42 :=
  SchrittHoehe.rohhoehe_scharf o ent
    (Minoren.paarteiler o pr ent rk six 0) (Minoren.paarteiler o pr ent rk six 1)
    (Minoren.paarteiler o pr ent rk six 2)

theorem ohne_sechsklassen {r : Raw} {p q : ℕ} (o : Ordered r) (pr : Primitive r)
    (ent : EqualProduct r) (rk : RankTwo r p q) : ¬Sechs r := by
  intro six
  have bound := (lokale_hoehe o pr ent rk six).2
  exact sechs_unter_hoehe o pr ent rk six (bound.trans_le (by decide))

theorem populationen_ohne_sechs {P Q : Zustand} (pp : passiv P) (pq : passiv Q)
    (mp : normiert1 P) (mq : normiert1 Q) (en : energie P=energie Q) (diff : P≠Q)
    (hs : entropie P=entropie Q) :
    ∃! r : Raw, Ordered r ∧ Primitive r ∧ (dargestellt P Q r ∨ dargestellt Q P r) ∧
      EqualProduct r ∧ ((∃ p q, RankTwo r p q) → ¬Sechs r) := by
  obtain ⟨r,⟨o,pr,rr⟩,uniq⟩ := eindeutiger_primitiver_rohsatz pp pq mp mq en diff
  have eq := gleichentropie_liefert_rohprodukt o rr hs
  refine ⟨r,⟨o,pr,rr,eq,?_⟩,?_⟩
  · rintro ⟨p,q,rk⟩
    exact ohne_sechsklassen o pr eq rk
  · rintro u ⟨ou,pu,ru,_⟩
    exact uniq u ⟨ou,pu,ru⟩

#print axioms lokale_hoehe
#print axioms ohne_sechsklassen
#print axioms populationen_ohne_sechs
end SechsNetz
