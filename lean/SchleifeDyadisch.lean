import SternRoh
import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic

/-! The divisibility obstruction for a dyadic loop. -/
namespace Sechs.Schleife
open Vierstern

private theorem wachstum {k : ℕ} (h : 2≤k) : k+1<2^k := by
  induction k,h using Nat.le_induction with
  | base => decide
  | succ k hk ih => rw [pow_succ]; omega

private theorem vp_mul_zweier {p n : ℕ} (no : ¬p∣2) (pos : 0<n) (k : ℕ) :
    vp p (2^k*n)=vp p n := by
  simp only [vp,Nat.factorization_mul (pow_ne_zero _ (by decide : (2:ℕ)≠0)) pos.ne',Finsupp.add_apply,
    Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul,Nat.factorization_eq_zero_of_not_dvd no,
    mul_zero,zero_add]

private theorem ungerade_zeile {r : Raw} {p k : ℕ} (o : Ordered r) (ent : EqualProduct r)
    (no : ¬p∣2) (hv : r.v=2*r.t) (hw : w r=2^k*r.c) :
    (A r:ℤ)*vp p (A r)-(r.a:ℤ)*vp p r.a=(r.t:ℤ)*(2*vp p r.t-vp p r.c) := by
  have row := product_row o ent p
  have hb : b r=2^2*r.t := by unfold b; omega
  have vv : vp p r.v = vp p r.t := by
    simpa [hv] using vp_mul_zweier no o.1 1
  have vb : vp p (b r) = vp p r.t := hb ▸ vp_mul_zweier no o.1 2
  have vw : vp p (w r) = vp p r.c := hw ▸ vp_mul_zweier no o.2.1 _
  rw [vv,vb,vw] at row
  unfold w b at row
  rw [hv] at row
  push_cast at row
  linear_combination -row

theorem zwei_potenzen {r : Raw} {k : ℕ} (o : Ordered r) (pr : Primitive r)
    (hv : r.v=2*r.t) (hw : w r=2^k*r.c) (hk : 2≤k) : ¬EqualProduct r := by
  intro ent
  let M := 2^k-1
  have mp : k<M := by have := wachstum hk; dsimp [M]; omega
  have plus : M+1=2^k := by have := wachstum hk; dsimp [M]; omega
  have t : r.t=M*r.c := by unfold w at hw; rw [←plus,add_mul,one_mul] at hw; omega
  have mt : M∣r.t := ⟨r.c,t⟩
  have ct : r.c∣r.t := t ▸ dvd_mul_left _ _
  have M2 : ¬2∣M := by
    have even : 2∣2^k := dvd_pow_self 2 (by omega)
    omega
  have ⟨ap,_,cp,Ap,_⟩ := range_counts o
  have ma : M∣r.a := by
    apply (Nat.factorization_le_iff_dvd (by omega) ap.ne').mp
    intro p
    by_cases pp : p.Prime
    · by_cases two : p=2
      · subst p
        rw [Nat.factorization_eq_zero_of_not_dvd M2]
        omega
      have no : ¬p∣2 := fun h => two ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp h)
      have half := ungerade_zeile o ent no hv hw
      have under := (Nat.factorization_le_iff_dvd (by omega) o.1.ne').mpr mt p
      have mid := (Nat.factorization_le_iff_dvd cp.ne' o.1.ne').mpr ct p
      by_contra! h
      have too : r.a.factorization p < r.t.factorization p := by omega
      have G : Nat.gcd r.t (A r)=Nat.gcd r.t r.a := by simp [A]
      have g := congrArg (fun z : ℕ => z.factorization p) G
      simp only [Nat.factorization_gcd o.1.ne' Ap.ne',Nat.factorization_gcd o.1.ne' ap.ne',
        Finsupp.inf_apply] at g
      have eq : vp p (A r)=vp p r.a := by unfold vp; congr 1; omega
      rw [eq] at half
      unfold A at half
      push_cast at half
      have tpos : (0:ℤ)<r.t := by exact_mod_cast o.1
      have key : vp p r.a=2*vp p r.t-vp p r.c := by
        apply mul_left_cancel₀ tpos.ne' (M₀:=ℤ) (a:=(r.t:ℤ))
        linear_combination half
      unfold vp at key
      omega
    · rw [Nat.factorization_eq_zero_of_not_prime _ pp]
      omega
  have cop : M.Coprime r.c := by
    apply Nat.coprime_of_dvd
    intro p pp pm pc
    have a1 := pm.trans ma
    have t1 := pm.trans mt
    have v1 : p∣r.v := hv ▸ dvd_mul_of_dvd_right t1 _
    have b1 : p∣b r := dvd_add v1 (dvd_mul_of_dvd_right t1 _)
    exact pp.not_dvd_one (pr ▸ Nat.dvd_gcd (Nat.dvd_gcd a1 b1) (Nat.dvd_gcd pc t1))
  have vv : vp 2 (w r)=(k:ℤ)+vp 2 r.c := by
    rw [hw]
    simp [vp,Nat.factorization_mul (pow_ne_zero k (by decide : (2:ℕ)≠0)) cp.ne',
      Nat.prime_two.factorization_pow,Finsupp.add_apply]
  have row := product_row o ent 2
  rw [vv] at row
  have z := congrArg (Int.castRingHom (ZMod M)) row
  simp only [map_add,map_mul,map_natCast] at z
  have za := (ZMod.natCast_eq_zero_iff ..).mpr ma
  have zt := (ZMod.natCast_eq_zero_iff ..).mpr mt
  have zA : (A r:ZMod M)=0 := by simp [A,za,zt]
  have zv : (r.v:ZMod M)=0 := by simp [hv,zt]
  have zb : (b r:ZMod M)=0 := by simp [b,zv,zt]
  have zw : (w r:ZMod M)=(r.c:ZMod M) := by simp [w,zt]
  rw [za,zv,zb,zA,zw] at z
  have ck : ((r.c*k:ℕ):ZMod M)=0 := by push_cast; linear_combination -z
  have dv := cop.dvd_of_dvd_mul_left ((ZMod.natCast_eq_zero_iff ..).mp ck)
  exact (not_le_of_gt mp) (Nat.le_of_dvd (by omega) dv)

#print axioms zwei_potenzen
end Sechs.Schleife
