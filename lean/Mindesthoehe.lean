import KlassischeBasis
import DreifachAnker

/-! A lower bound for raw counts from a prime-power rational ratio. -/
namespace Sechs.Wieferich
set_option exponentiation.threshold 2048
open Vierstern

private theorem groesse {p u d J a x y z : ℕ} (p0 : 80<p)
    (jp : 0<J) (up : 0<u) (dp : 0<d) (zp : 0<z) (yp : 0<y)
    (xy : y<x) (xa : x≤a) (za : z≤a)
    (outer : x*z=J*u^p) (middle : y^2=J*d^p)
    (res : 4*(u:ZMod p)=(d:ZMod p) ∨ 4*(u:ZMod p)=-(d:ZMod p)) :
    4^p<a := by
  by_contra! h
  have yb : y≤a := xy.le.trans xa
  have limit (v : ℕ) (vv : v^p≤a^2) : v≤16 := by
    by_contra! large
    have low := Nat.pow_lt_pow_left large (show p≠0 by omega)
    have cap : a^2≤16^p := calc
      _ ≤ (4^p)^2 := Nat.pow_le_pow_left h 2
      _ = (4^2)^p := by rw [←pow_mul,←pow_mul,Nat.mul_comm]
      _ = _ := rfl
    omega
  have usmall := limit u
    ((Nat.le_mul_of_pos_left _ jp).trans (outer ▸ (by simpa [pow_two] using Nat.mul_le_mul xa za)))
  have dsmall := limit d
    ((Nat.le_mul_of_pos_left _ jp).trans (middle ▸ Nat.pow_le_pow_left yb 2))
  have same : 4*u=d := by
    rcases res with eq|neg
    · have R := (ZMod.natCast_eq_natCast_iff' (4*u) d p).mp (by simpa using eq)
      simpa only [Nat.mod_eq_of_lt (by omega : 4*u<p),Nat.mod_eq_of_lt (by omega : d<p)] using R
    · have Z : (((4*u+d):ℕ):ZMod p)=0 := by
        push_cast
        linear_combination neg
      have dv := (ZMod.natCast_eq_zero_iff _ _).mp Z
      have le := Nat.le_of_dvd (show 0<4*u+d by omega) dv
      omega
  have big : 4^p*(x*z)=y^2 := by rw [outer,middle,←same,mul_pow]; ring
  have lt : y^2 < 4^p*(x*z) := calc
    _ < y*(x*z) := by simpa [pow_two] using Nat.mul_lt_mul_of_pos_left (xy.trans_le (Nat.le_mul_of_pos_right x zp)) yp
    _ ≤ _ := Nat.mul_le_mul_right _ (yb.trans h)
  omega

theorem am_rohpaar {r : Raw} (s : Arms) {p : ℕ} (hp : p.Prime) (odd : 2<p) (o : Ordered r)
    (ent : EqualProduct r) (hx : p∣X r s) (hy : p∣Y r s) (hz : p∣Z r s) (nt : ¬p∣r.t)
    (nx : ¬p∣Lx r s) (ny : ¬p∣Ly r s) (nz : ¬p∣Lz r s) : 4^1093<A r := by
  obtain ⟨J,u,d,ju,uu,dd,outer,middle⟩ :=
    Sechs.Dreieck.gegenpotenz s hp o ent hx hy hz nt nx ny nz
  have geo := Sechs.Dreieck.gegenanker_modquadrat s hp o ent hx hy hz nx ny nz
  have pmin := untere_primzahl hp odd (Sechsklassen.Wieferich.vierer hp odd ju uu dd outer middle geo)
  have both : Lx r s*Lz r s*d^p=(Ly r s)^2*u^p := by rw [outer,middle]; ring
  have res := Sechs.Dreieck.fermat_gegenenden s hp hx hy hz nt both
  obtain ⟨_,_,_,_,yp,zp,_⟩ := center_leaf_range o s
  have ranges : Ly r s<Lx r s ∧ Lx r s≤A r ∧ Lz r s≤A r := by
    have R := range_counts o
    rcases s with ⟨i,j,k⟩
    cases i <;> cases j <;> cases k <;> simp only [Lx,Ly,Lz,leaf,Bool.false_eq_true,↓reduceIte] <;>
      unfold Ordered A b w at * <;> omega
  have pos (v : ℕ) (v0 : ¬p∣v) : 0<v := by
    by_contra! h
    have e : v=0 := by omega
    exact v0 (by rw [e]; exact dvd_zero _)
  have big := groesse (by omega : 80<p) (pos _ ju) (pos _ uu) (pos _ dd) zp yp
    ranges.1 ranges.2.1 ranges.2.2 outer middle res
  exact lt_of_le_of_lt (Nat.pow_le_pow_right (by decide : 0<4) pmin) big

#print axioms am_rohpaar
end Sechs.Wieferich
