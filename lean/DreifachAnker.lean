import SternRoh
import SchrittWurzeln
import Mathlib.Tactic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.Coprime.Lemmas

/-! Opposite-endpoint power and the necessary Wieferich congruence. -/
namespace Sechs.Dreieck
open Vierstern

theorem anker {r : Raw} (s : Arms) {g : ℕ} (o : Ordered r) (ent : EqualProduct r)
    (hx : g ∣ X r s) (hy : g ∣ Y r s) (hz : g ∣ Z r s)
    (cop : g.Coprime r.t) (q : ℕ) :
    (g:ℤ) ∣ vp q (Lx r s) + vp q (Lz r s) - 2*vp q (Ly r s) := by
  have x := arm_freeze q r.a r.t s.x
  have y := arm_freeze q r.v (2*r.t) s.y
  have z := arm_freeze q r.c r.t s.z
  change (A r:ℤ)*vp q (A r) - _ - (X r s:ℤ)*dx r q = (r.t:ℤ)*vp q (Lx r s) at x
  change (b r:ℤ)*vp q (b r) - _ - (Y r s:ℤ)*(vp q (b r)-vp q r.v) =
    ((2*r.t:ℕ):ℤ)*vp q (Ly r s) at y
  change (w r:ℤ)*vp q (w r) - _ - (Z r s:ℤ)*dz r q = (r.t:ℤ)*vp q (Lz r s) at z
  have zy : vp q (b r)-vp q r.v = -dy r q := by unfold dy; ring
  rw [zy, Nat.cast_mul, Nat.cast_ofNat] at y
  have row := product_row o ent q
  obtain ⟨jx,jxe⟩ := hx
  obtain ⟨jy,jye⟩ := hy
  obtain ⟨jz,jze⟩ := hz
  have gx : (X r s:ℤ) = g*jx := by exact_mod_cast jxe
  have gy : (Y r s:ℤ) = g*jy := by exact_mod_cast jye
  have gz : (Z r s:ℤ) = g*jz := by exact_mod_cast jze
  rw [gx] at x
  rw [gy] at y
  rw [gz] at z
  obtain ⟨m,n,bez⟩ := cop.isCoprime
  let L := vp q (Lx r s) + vp q (Lz r s) - 2*vp q (Ly r s)
  let J := (jx:ℤ)*dx r q + (jy:ℤ)*dy r q + (jz:ℤ)*dz r q
  have eq : r.t*L = -(g:ℤ)*J := by
    dsimp [L,J]
    linear_combination -x + y - z - row
  refine ⟨m*L-n*J,?_⟩
  change L=_
  linear_combination n*eq - L*bez

private theorem complementary {p : ℕ} {a t : ℕ} (chosen : Bool)
    (h : p ∣ center chosen a (a+t)) :
    (leaf chosen a (a+t):ZMod p) = (if chosen then -(t:ZMod p) else t) := by
  have k := (ZMod.natCast_eq_zero_iff _ _).mpr h
  cases chosen <;> simp [center,leaf] at * <;> linear_combination k

theorem fermat_gegenenden {r : Raw} (s : Arms) {p u d : ℕ} (hp : p.Prime)
    (hx : p ∣ X r s) (hy : p ∣ Y r s) (hz : p ∣ Z r s) (ht : ¬p ∣ r.t)
    (power : Lx r s * Lz r s * d^p = (Ly r s)^2 * u^p) :
    (4*(u:ZMod p)=(d:ZMod p)) ∨ (4*(u:ZMod p)=-(d:ZMod p)) := by
  letI : Fact p.Prime := ⟨hp⟩
  have t0 : (r.t:ZMod p) ≠ 0 := by simpa [ZMod.natCast_eq_zero_iff] using ht
  have x := complementary s.x hx
  have y := complementary s.y hy
  have z := complementary s.z hz
  change (Lx r s:ZMod p)=_ at x
  change (Ly r s:ZMod p)=_ at y
  change (Lz r s:ZMod p)=_ at z
  have py : (Lx r s:ZMod p)*Lz r s*(d:ZMod p)^p = (Ly r s:ZMod p)^2*(u:ZMod p)^p := by
    simpa only [Nat.cast_mul,Nat.cast_pow] using congrArg (fun n : ℕ => (n : ZMod p)) power
  rw [ZMod.pow_card,ZMod.pow_card,x,y,z] at py
  push_cast at py
  have tt := pow_ne_zero 2 t0
  rcases s with ⟨i,j,k⟩
  cases i <;> cases j <;> cases k <;> simp only [Bool.false_eq_true,↓reduceIte] at py <;>
    first | left; apply mul_left_cancel₀ tt; linear_combination -py
          | right; apply mul_left_cancel₀ tt; linear_combination -py

theorem gegenpotenz {r : Raw} (s : Arms) {p : ℕ} (hp : p.Prime) (o : Ordered r)
    (ent : EqualProduct r) (hx : p ∣ X r s) (hy : p ∣ Y r s) (hz : p ∣ Z r s)
    (nt : ¬ p ∣ r.t) (nx : ¬ p ∣ Lx r s) (ny : ¬p ∣ Ly r s) (nz : ¬p ∣ Lz r s) :
    ∃ J u d : ℕ, ¬p∣J ∧ ¬p∣u ∧ ¬p∣d ∧
      Lx r s * Lz r s=J*u^p ∧ (Ly r s)^2=J*d^p := by
  let M := Lx r s * Lz r s
  let N := (Ly r s)^2
  obtain ⟨_,_,_,xp,yp,zp,_⟩ := center_leaf_range o s
  have pm : 0<M := Nat.mul_pos xp zp
  have pn : 0<N := Nat.pow_pos yp
  have rm : ¬p∣M := by exact fun h => (hp.dvd_mul.mp h).elim nx nz
  have rn : ¬p∣N := fun h => ny (hp.dvd_of_dvd_pow h)
  have lines (q : ℕ) : (p:ℤ) ∣ vp q M-vp q N := by
    have row := anker s o ent hx hy hz (hp.coprime_iff_not_dvd.mpr nt) q
    simpa [M,N,vp,Nat.factorization_mul xp.ne' zp.ne',Nat.factorization_pow,
      Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul] using row
  have out : ∃ J u d : ℕ, M=J*u^p ∧ N=J*d^p := by
    rcases lt_trichotomy M N with lt|eq|gt
    · have rev (q : ℕ) : (p:ℤ) ∣ vp q N-vp q M := by
        simpa only [neg_sub] using dvd_neg.mpr (lines q)
      obtain ⟨J,D,U,_,_,_,m,n⟩ := FuenfPopulation.gemeinsame_potenz pm lt rev
      exact ⟨J,U,D,m,n⟩
    · exact ⟨M,1,1,by simp,by simp [eq]⟩
    · obtain ⟨J,U,D,_,_,_,n,m⟩ := FuenfPopulation.gemeinsame_potenz pn gt lines
      exact ⟨J,U,D,m,n⟩
  obtain ⟨J,u,d,m,n⟩ := out
  have jp : ¬ p∣J := fun h => rm (m ▸ dvd_mul_of_dvd_left h _)
  have up : ¬ p∣u := fun h => rm (m ▸ dvd_mul_of_dvd_right (h.trans (dvd_pow_self u hp.pos.ne')) _)
  have dp : ¬ p∣d := fun h => rn (n ▸ dvd_mul_of_dvd_right (h.trans (dvd_pow_self d hp.pos.ne')) _)
  exact ⟨J,u,d,jp,up,dp,m,n⟩

private def pol {R : Type*} [Ring R] (i : Bool) : R := if i then 1 else -1
private def term (p n : ℕ) : ZMod (p^2) := (n:ZMod (p^2))*(n.factorization p:ℕ)

private theorem term_ein {p n : ℕ} (hp : p.Prime) (dn : p∣n) (hn : 0<n) :
    term p n=(n:ZMod (p^2)) := by
  by_cases h : p^2∣n
  · have zero := (ZMod.natCast_eq_zero_iff _ _).mpr h
    simp [term,zero]
  · have one := (hp.dvd_iff_one_le_factorization hn.ne').mp dn
    have nottwo := (hp.pow_dvd_iff_le_factorization (k:=2) hn.ne').not.mp h
    have exactone : n.factorization p=1 := by omega
    simp [term,exactone]

private theorem term_aus {p n : ℕ} (nd : ¬p∣n) : term p n=0 := by
  simp [term,Nat.factorization_eq_zero_of_not_dvd nd]

private theorem auswahl {p l h : ℕ} (hp : p.Prime) (i : Bool) (pl : 0<l) (ph : 0<h)
    (yes : p∣center i l h) (no : ¬p∣leaf i l h) :
    term p h - term p l = pol i * (center i l h:ZMod (p^2)) := by
  cases i
  · change p∣l at yes
    change ¬p∣h at no
    simp [pol,center,term_ein hp yes pl,term_aus no]
  · change p∣h at yes
    change ¬p∣l at no
    simp [pol,center,term_ein hp yes ph,term_aus no]

private theorem gegenstelle {k : ℕ} (i : Bool) (a t : ℕ) :
    (leaf i a (a+t):ZMod k)=(center i a (a+t):ZMod k)-pol i*(t:ZMod k) := by
  cases i <;> simp [leaf,center,pol]

theorem gegenanker_modquadrat {r : Raw} (s : Arms) {p : ℕ} (hp : p.Prime) (o : Ordered r)
    (ent : EqualProduct r) (hx : p∣X r s) (hy : p∣Y r s) (hz : p∣Z r s)
    (nx : ¬p∣Lx r s) (ny : ¬p∣Ly r s) (nz : ¬p∣Lz r s) :
    4*(Lx r s:ZMod (p^2))*Lz r s=(Ly r s:ZMod (p^2))^2 ∨
    4*(Lx r s:ZMod (p^2))*Lz r s=-(Ly r s:ZMod (p^2))^2 := by
  obtain ⟨pa,pv,pc,pA,pb,pw,_⟩ := range_counts o
  have prod := product_row o ent p
  have same : r.a*r.a.factorization p+(b r)*(b r).factorization p+r.c*r.c.factorization p =
      (A r)*(A r).factorization p+r.v*r.v.factorization p+(w r)*(w r).factorization p := by
    unfold vp at prod
    exact_mod_cast prod
  have line := congrArg (fun n : ℕ => (n:ZMod (p^2))) same
  push_cast at line
  have weighted : term p (A r)-term p r.a-(term p (b r)-term p r.v)+(term p (w r)-term p r.c)=0 := by
    dsimp [term]
    linear_combination -line
  rw [auswahl hp s.x pa pA hx nx, auswahl hp s.y pv pb hy ny, auswahl hp s.z pc pw hz nz] at weighted
  change pol s.x*(X r s:ZMod (p^2))-pol s.y*(Y r s:ZMod (p^2))+pol s.z*(Z r s:ZMod (p^2))=0 at weighted
  have xz : (X r s:ZMod (p^2))*Z r s=0 := by
    rw [← Nat.cast_mul,ZMod.natCast_eq_zero_iff,pow_two]
    exact Nat.mul_dvd_mul hx hz
  have yy : (Y r s:ZMod (p^2))^2=0 := by
    rw [← Nat.cast_pow,ZMod.natCast_eq_zero_iff]
    exact pow_dvd_pow_of_dvd hy 2
  have lx := gegenstelle (k:=p^2) s.x r.a r.t
  have ly := gegenstelle (k:=p^2) s.y r.v (2*r.t)
  have lz := gegenstelle (k:=p^2) s.z r.c r.t
  change (Lx r s:ZMod (p^2))=(X r s:ZMod (p^2))-_ at lx
  change (Ly r s:ZMod (p^2))=(Y r s:ZMod (p^2))-_ at ly
  change (Lz r s:ZMod (p^2))=(Z r s:ZMod (p^2))-_ at lz
  rw [lx,ly,lz]
  push_cast
  rcases s with ⟨i,j,k⟩
  cases i <;> cases j <;> cases k <;> simp only [pol,Bool.false_eq_true,↓reduceIte] at weighted ⊢ <;>
    first | left; linear_combination 4*xz-yy-4*(r.t:ZMod (p^2))*weighted
          | right; linear_combination 4*xz+yy+4*(r.t:ZMod (p^2))*weighted

#print axioms anker
#print axioms gegenpotenz
#print axioms gegenanker_modquadrat
#print axioms fermat_gegenenden
end Sechs.Dreieck
