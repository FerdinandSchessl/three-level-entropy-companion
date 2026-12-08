import Zentrenhoehe
import GemeinsamePrimstelle
import ZwoelfKlassen

/-! Valuation profiles on the third edge. -/
namespace Eigenuhr.AussenZ
open Vierstern Vierstern.Pfad FuenfAnker FuenfPopulation

def xIndex (hoch : Bool) : E := if hoch then 1 else 0
def yIndex (hoch : Bool) : E := if hoch then 3 else 2
def zIndex (hoch : Bool) : E := if hoch then 5 else 4

def EchteZLage (r : Raw) (s : Axis → Bool) : Prop :=
  ∀ i j, SameClass r (ende i) (ende j) ↔ partition (xIndex (s 0),yIndex (s 1)) i j

theorem endeX (h : Bool) : ende (xIndex h)=⟨0,h⟩ := by cases h <;> rfl
theorem endeY (h : Bool) : ende (yIndex h)=⟨1,h⟩ := by cases h <;> rfl
theorem endeZ (h : Bool) : ende (zIndex h)=⟨2,h⟩ := by cases h <;> rfl

theorem verbundene_klassen {r : Raw} {s : Axis → Bool} (lage : EchteZLage r s) :
    SameClass r ⟨0,s 0⟩ ⟨1,s 1⟩ := by
  rw [← endeX,← endeY]
  exact (lage _ _).mpr (Or.inr (Or.inl ⟨rfl,rfl⟩))

private theorem getrennt_vom_zentrum {r : Raw} {s : Axis → Bool} (lage : EchteZLage r s)
    (b : Bool) : ¬SameClass r ⟨2,b⟩ ⟨0,s 0⟩ := by
  have split : ∀ x y z, ¬partition (xIndex x,yIndex y) (zIndex z) (xIndex x) := by
    unfold partition; decide
  rw [← endeZ,← endeX,lage]
  exact split _ _ _

theorem gegenende_frei {l a d : ℕ} (k : Bool) (hit : l ∣ center k a (a+d))
    (nz : ¬l ∣ d) : ¬l ∣ leaf k a (a+d) := by
  cases k <;> simp only [center,leaf,Bool.false_eq_true,↓reduceIte] at hit ⊢
  · intro hh; exact nz ((Nat.dvd_add_right hit).mp hh)
  · intro hh; exact nz ((Nat.dvd_add_right hh).mp hit)

private theorem z_faellt_ins_zentrum {r : Raw} {p q l : ℕ} (o : Ordered r)
    (h : EqualProduct r) (rank : RankTwo r p q) (s : Axis → Bool)
    (join : SameClass r ⟨0,s 0⟩ ⟨1,s 1⟩) (zero : leafRow r s l=0)
    (diffz : dz r l≠0) : SameClass r ⟨2,s 2⟩ ⟨0,s 0⟩ := by
  obtain ⟨Y,cx,_,rows⟩ := component_anchor o h rank (Equiv.refl _) s join
  change (selected r s 0:ℚ)=Y*(tx r p q:ℚ) at cx
  have z := rows l
  change (r.t:ℚ)*(leafRow r s l:ℚ)=(Y*(tz r p q:ℚ)-selected r s 2)*(dz r l:ℚ) at z
  rw [zero,Int.cast_zero,mul_zero] at z
  have notz : (dz r l:ℚ)≠0 := by exact_mod_cast diffz
  have cz := sub_eq_zero.mp ((mul_eq_zero.mp z.symm).resolve_right notz)
  have xp : (0:ℚ)<selected r s 0 := by exact_mod_cast raw_pos o ⟨0,s 0⟩
  have zp : (0:ℚ)<selected r s 2 := by exact_mod_cast raw_pos o ⟨2,s 2⟩
  have txnz : tx r p q≠0 := by intro zero; rw [zero,Int.cast_zero,mul_zero] at cx; exact xp.ne' cx
  apply class_from_raw_and_tangent o h txnz (a:=(selected r s 2:ℚ)/(selected r s 0:ℚ))
    (div_pos zp xp)
  · exact (div_mul_cancel₀ _ xp.ne').symm
  · change (tz r p q:ℚ)=_*(tx r p q:ℚ)
    field_simp
    rw [← cz,cx]
    ring

private theorem armgewicht (k : Bool) (l lo hi : ℕ) :
    (if k then 1 else -1 : ℤ)*
        ((center k lo hi:ℤ)*vp l (center k lo hi) - (leaf k lo hi:ℤ)*vp l (leaf k lo hi)) =
      (hi:ℤ)*vp l hi - (lo:ℤ)*vp l lo := by cases k <;> simp [center,leaf]

private theorem gewogene_zeile {r : Raw} (o : Ordered r) (h : EqualProduct r)
    (s : Axis → Bool) (l : ℕ) :
    (if s 0 then 1 else -1 : ℤ) *
       ((selected r s 0:ℤ)*vp l (selected r s 0)-(opposite r s 0:ℤ)*vp l (opposite r s 0)) -
    (if s 1 then 1 else -1 : ℤ) *
       ((selected r s 1:ℤ)*vp l (selected r s 1)-(opposite r s 1:ℤ)*vp l (opposite r s 1)) +
       (w r:ℤ)*vp l (w r)-(r.c:ℤ)*vp l r.c=0 := by
  simp only [select_eq,opposite_eq,armgewicht]
  have eqn := product_row o h l
  change (A r:ℤ)*vp l (A r)-(r.a:ℤ)*vp l r.a -
    ((b r:ℤ)*vp l (b r)-(r.v:ℤ)*vp l r.v) +
    (w r:ℤ)*vp l (w r)-(r.c:ℤ)*vp l r.c=0
  linarith only [eqn]

theorem ungerade_zentrumspunkte {r : Raw} {p q l : ℕ} (o : Ordered r)
    (h : EqualProduct r) (rank : RankTwo r p q) (s : Axis → Bool) (lage : EchteZLage r s)
    (lp : l.Prime) (l2 : l≠2) (lt : ¬l ∣ r.t)
    (xc : l ∣ selected r s 0) (yc : l ∣ selected r s 1) :
    s 0=s 1 ∧ ¬l ∣ r.c ∧ ¬l ∣ w r ∧
    selected r s 0 * (selected r s 0).factorization l =
      selected r s 1 * (selected r s 1).factorization l := by
  have l2t : ¬l ∣ 2*r.t := by
    intro dv
    exact l2 ((Nat.prime_dvd_prime_iff_eq lp Nat.prime_two).mp ((lp.dvd_mul.mp dv).resolve_right lt))
  have nfx : ¬l ∣ opposite r s 0 := by
    rw [opposite_eq]
    rw [select_eq] at xc
    exact gegenende_frei _ xc lt
  have ngy : ¬l ∣ opposite r s 1 := by
    rw [opposite_eq]
    rw [select_eq] at yc
    exact gegenende_frei _ yc l2t
  have join := verbundene_klassen lage
  have nz (b : Bool) : ¬l ∣ rawValue r ⟨2,b⟩ := by
    intro hit
    let sr : Axis → Bool := ![s 0,s 1,b]
    have nr : ¬l ∣ rawValue r ⟨2,!b⟩ := by
      have kc : l ∣ center b r.c (r.c+r.t) := by cases b <;> exact hit
      have rest := gegenende_frei b kc lt
      cases b <;> exact rest
    have zrow : leafRow r sr l=0 := by
      change vp l (opposite r s 0)-2*vp l (opposite r s 1)+vp l (rawValue r ⟨2,!b⟩)=0
      rw [vp_zero nfx,vp_zero ngy,vp_zero nr]
      decide
    have nonzero : dz r l≠0 := by
      have yes := vp_pos lp (raw_pos o _).ne' hit
      have no := vp_zero nr
      cases b <;> change vp l (w r)-vp l r.c≠0 <;> simp [rawValue] at yes no <;> omega
    exact getrennt_vom_zentrum lage b (z_faellt_ins_zentrum o h rank sr join zrow nonzero)
  have nc : ¬l ∣ r.c := nz false
  have nw : ¬l ∣ w r := nz true
  have sum := gewogene_zeile o h s l
  rw [vp_zero nfx,vp_zero ngy,vp_zero nc,vp_zero nw] at sum
  have xp : (0:ℤ)<selected r s 0 := by exact_mod_cast raw_pos o ⟨0,s 0⟩
  have yp : (0:ℤ)<selected r s 1 := by exact_mod_cast raw_pos o ⟨1,s 1⟩
  have xv := vp_pos lp (raw_pos o ⟨0,s 0⟩).ne' xc
  have yv := vp_pos lp (raw_pos o ⟨1,s 1⟩).ne' yc
  change 0 < vp l (selected r s 0) at xv
  change 0 < vp l (selected r s 1) at yv
  have xw := mul_pos xp xv
  have yw := mul_pos yp yv
  have sign : s 0=s 1 ∧
      (selected r s 0:ℤ)*vp l (selected r s 0)=(selected r s 1:ℤ)*vp l (selected r s 1) := by
    cases ix : s 0 <;> cases iy : s 1 <;> simp [ix,iy] at sum ⊢ <;> omega
  unfold vp at sign
  exact ⟨sign.1,nc,nw,by exact_mod_cast sign.2⟩

theorem ungerades_primprofil {r : Raw} {p q l g m n : ℕ} (o : Ordered r)
    (h : EqualProduct r) (rank : RankTwo r p q) (s : Axis → Bool) (lage : EchteZLage r s)
    (xc : selected r s 0=g*m) (yc : selected r s 1=g*n)
    (mn : n<m) (cop : m.Coprime n) (lp : l.Prime) (l2 : l≠2)
    (lg : l ∣ g) (lt : ¬l ∣ r.t) :
    s 0=s 1 ∧ l ∣ n ∧ (m-n)*g.factorization l=n*n.factorization l ∧
      m-n ∣ n.factorization l := by
  have x : l ∣ selected r s 0 := xc ▸ dvd_mul_of_dvd_left lg _
  have y : l ∣ selected r s 1 := yc ▸ dvd_mul_of_dvd_left lg _
  obtain ⟨same,_,_,bal⟩ := ungerade_zentrumspunkte o h rank s lage lp l2 lt x y
  rw [xc,yc] at bal
  have dcp := (Nat.coprime_sub_self_left mn.le).mpr cop
  have prodpos : 0<g*n := yc ▸ raw_pos o ⟨1,s 1⟩
  have gp : 0<g := Nat.pos_of_ne_zero (left_ne_zero_of_mul prodpos.ne')
  have np : 0<n := Nat.pos_of_ne_zero (right_ne_zero_of_mul prodpos.ne')
  have eqm : n+(m-n)=m := by omega
  have usebal : g*(n+(m-n))*(g*(n+(m-n))).factorization l=g*n*(g*n).factorization l := by
    simpa only [eqm] using bal
  exact ⟨same, FuenfAnker.ordinary_numbers lp gp np (by omega) dcp lg usebal⟩

theorem ungerader_potenzteil {r : Raw} {p q g m n : ℕ} (o : Ordered r)
    (h : EqualProduct r) (rank : RankTwo r p q) (s : Axis → Bool) (lage : EchteZLage r s)
    (xc : selected r s 0=g*m) (yc : selected r s 1=g*n) (mn : n<m) (cop : m.Coprime n) :
    let P := g.primeFactors.filter fun l => l≠2 ∧ ¬l ∣ r.t
    (∏ l ∈ P, l^(g.factorization l)) = (∏ l ∈ P, l^(n.factorization l/(m-n)))^n := by
  dsimp only
  rw [← Finset.prod_pow]
  apply Finset.prod_congr rfl
  intro l hl
  obtain ⟨lgp,l2,lt⟩ := Finset.mem_filter.mp hl
  have lp := Nat.prime_of_mem_primeFactors lgp
  have lg := Nat.dvd_of_mem_primeFactors lgp
  obtain ⟨_,_,ex,dv⟩ := ungerades_primprofil o h rank s lage xc yc mn cop lp l2 lg lt
  rw [← pow_mul]
  congr 1
  have hd : 0<m-n := by omega
  apply Nat.eq_of_mul_eq_mul_left hd
  calc (m-n) * g.factorization l = n*n.factorization l := ex
       _ = (m-n)*(n.factorization l/(m-n)*n) := by
          have hmul := Nat.mul_div_cancel' dv
          nlinarith only [hmul]

#print axioms ungerades_primprofil
#print axioms ungerader_potenzteil
end Eigenuhr.AussenZ
