import SechsTraeger
import Mathlib.Data.Int.NatPrime

/-! Complementary minors in the six-class case. -/
namespace SechsNetz.Minoren
open Vierstern Vierstern.Pfad

def ort : Fin 4 → Endpoint := ![⟨0,true⟩,⟨0,false⟩,⟨1,true⟩,⟨2,false⟩]

def zeile (r : Raw) (p : ℕ) : Fin 4 → ℤ :=
  ![vp p (A r)+vp p (w r)-2*vp p r.v, 2*vp p r.v-vp p r.a-vp p (w r),dy r p,dz r p]

def um : Fin 3 → Fin 4 → Fin 4 := ![![0,1,2,3],![0,2,1,3],![0,3,1,2]]

def prodVier {R : Type*} [Add R] [Mul R] (P N : Fin 4 → R) : R :=
  P 0*N 0+P 1*N 1+P 2*N 2+P 3*N 3

private theorem um_ok {R : Type*} [CommRing R] (P N : Fin 4 → R) (j : Fin 3) :
    prodVier (P ∘ um j) (N ∘ um j)=prodVier P N := by
  fin_cases j <;> simp [prodVier,um] <;> ring

theorem ebenenzeile {r : Raw} {x y z h : ℚ} (v : InPlane r x y z h) (p : ℕ) (j : Fin 3) :
    prodVier ((fun i => (zeile r p i:ℚ)) ∘ um j) ((fun i => eval (ort i) x y z h) ∘ um j)=0 := by
  rw [um_ok]
  have hv := v p
  simp [prodVier,ort,zeile,eval,μ,dy,dz]
  linear_combination hv

theorem rohzeile {r : Raw} (o : Ordered r) (e : EqualProduct r) (p : ℕ) (j : Fin 3) :
    prodVier (zeile r p ∘ um j) ((fun i => (rawValue r (ort i):ℤ)) ∘ um j)=0 := by
  have v := ebenenzeile (raw_in_plane o e) p j
  simp only [prodVier,Function.comp_apply,eval_raw] at v ⊢
  exact_mod_cast v

private theorem frei_zwei {a b c d u v : ℤ} (det : a*d-b*c ≠ 0)
    (x : u*a+v*b=0) (y : u*c+v*d=0) : u=0 ∧ v=0 := by
  have hu : u*(a*d-b*c)=0 := by linear_combination d*x-b*y
  have hv : v*(a*d-b*c)=0 := by linear_combination a*y-c*x
  exact ⟨(mul_eq_zero.mp hu).resolve_right det,(mul_eq_zero.mp hv).resolve_right det⟩

theorem vier_spalten_frei {r : Raw} {p q : ℕ} (rk : RankTwo r p q) (j : Fin 3)
    {u v : ℤ} (null : ∀ i:Fin 4, u*zeile r p (um j i)+v*zeile r q (um j i)=0) : u=0 ∧ v=0 := by
  have auf : ∀ j : Fin 3, ∀ k : Fin 4, ∃ i : Fin 4, um j i=k := by decide +kernel
  have z (i : Fin 4) : u*zeile r p i+v*zeile r q i=0 := by
    obtain ⟨k,hk⟩ := auf j i
    exact hk ▸ null k
  have xx : u*dx r p+v*dx r q=0 := by
    have z0 := z 0
    have z1 := z 1
    simp [zeile,dx] at z0 z1 ⊢
    linear_combination z0+z1
  have yy : u*dy r p+v*dy r q=0 := z 2
  have zz : u*dz r p+v*dz r q=0 := z 3
  rcases rk.nonzero with h|h|h
  · exact frei_zwei (by simpa only [tx,mul_comm (dy r q) (dz r p)] using h) yy zz
  · exact frei_zwei (by simpa only [ty,mul_comm (dz r q) (dx r p)] using h) zz xx
  · exact frei_zwei (by simpa only [tz,mul_comm (dx r q) (dy r p)] using h) xx yy

theorem minor_nichtnull {a b c d : ℤ}
    (inj : ∀ u v : ℤ, u*a+v*b=0 → u*c+v*d=0 → u=0 ∧ v=0) : a*d-b*c≠0 := by
  intro zero
  have h := inj b (-a) (by ring) (by linear_combination -zero)
  have k := inj d (-c) (by linear_combination zero) (by ring)
  have absurd := inj 1 0 (by omega) (by omega)
  omega

private theorem vp_deckel {r : Raw} {p n : ℕ} (pp : p.Prime)
    (hn : 0<n) (upper : n≤A r) : 0≤vp p n ∧ vp p n ≤ (Nat.log 2 (A r):ℤ) := by
  have self : n.factorization p ≤ Nat.log p (A r) :=
    Nat.le_log_of_pow_le pp.one_lt ((Nat.le_of_dvd hn (Nat.ordProj_dvd n p)).trans upper)
  have m := self.trans (Nat.log_anti_left (by decide : 1<2) pp.two_le)
  unfold vp
  exact ⟨by apply Int.natCast_nonneg,by exact_mod_cast m⟩

theorem koeff_abs {r : Raw} (o : Ordered r) {p : ℕ} (pp : p.Prime) (i : Fin 4) :
    |zeile r p i|≤2*(Nat.log 2 (A r):ℤ) := by
  obtain ⟨pa,pv,pc,pA,pb,pw,_,bA,wA,aA,vA,cA⟩ := range_counts o
  have va := vp_deckel pp pa aA
  have vv := vp_deckel pp pv vA
  have vc := vp_deckel pp pc cA
  have vA' := vp_deckel pp pA (le_refl _)
  have vb := vp_deckel pp pb bA
  have vw := vp_deckel pp pw wA
  fin_cases i <;> simp [zeile,dy,dz,abs_le] <;> omega

theorem betrag_minor {r : Raw} {p q : ℕ} (o : Ordered r) (rk : RankTwo r p q)
    (k l : Fin 4) :
    (zeile r p k*zeile r q l-zeile r q k*zeile r p l).natAbs ≤ 8*(Nat.log 2 (A r))^2 := by
  have p1 := koeff_abs o rk.prime_p k
  have q1 := koeff_abs o rk.prime_q l
  have q2 := koeff_abs o rk.prime_q k
  have p2 := koeff_abs o rk.prime_p l
  have ma := mul_le_mul p1 q1 (abs_nonneg _) (by positivity)
  have mb := mul_le_mul q2 p2 (abs_nonneg _) (by positivity)
  rw [← abs_mul] at ma mb
  have upper := (abs_sub (zeile r p k*zeile r q l) (zeile r q k*zeile r p l)).trans (add_le_add ma mb)
  rw [← Int.natCast_natAbs] at upper
  exact_mod_cast (show ((zeile r p k*zeile r q l-zeile r q k*zeile r p l).natAbs:ℤ)
    ≤8*(Nat.log 2 (A r):ℤ)^2 by nlinarith only [upper])

end SechsNetz.Minoren
