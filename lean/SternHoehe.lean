import SternTeiler
import SternEbene
import Mathlib.Data.Nat.Log
import Mathlib.Algebra.Order.Ring.Abs

/-! Auxiliary integer bounds for raw heights. -/
namespace Vierstern

theorem center_divides_cofactor {r : Raw} {s : Arms} {p q : ℕ}
    (ord : Ordered r) (eq : EqualProduct r) (rank : RankTwo r p q) (cls : CentralClass r s) :
    X r s ∣ (tx r p q).natAbs * G r s := by
  obtain ⟨_,hy,hz⟩ := tangent_proportions ord eq rank cls
  let m := Nat.gcd (X r s) (Y r s)
  let i := Nat.gcdA (X r s) (Y r s)
  let j := Nat.gcdB (X r s) (Y r s)
  let k := Nat.gcdA m (Z r s)
  let l := Nat.gcdB m (Z r s)
  have h₁ : (m:ℤ) = (X r s:ℤ)*i+(Y r s:ℤ)*j := Nat.gcd_eq_gcd_ab _ _
  have h₂ : (G r s:ℤ) = (m:ℤ)*k+(Z r s:ℤ)*l := Nat.gcd_eq_gcd_ab _ _
  have hd : (X r s:ℤ) ∣ tx r p q*(G r s:ℤ) := by
    refine ⟨(tx r p q*i+ty r p q*j)*k+tz r p q*l,?_⟩
    rw [h₂,h₁]
    linear_combination j*k*hy + l*hz
  simpa only [Int.natAbs_mul,Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr hd

private theorem vp_bound {n N p : ℕ} (hn : 0 < n) (hle : n ≤ N) (hp : p.Prime) :
    n.factorization p ≤ Nat.log p N :=
  Nat.le_log_of_pow_le hp.one_lt ((Nat.le_of_dvd hn (Nat.ordProj_dvd n p)).trans hle)

private theorem diff_bound {a b n p : ℕ} (ha : 0 < a) (hb : 0 < b)
    (la : a ≤ n) (lb : b ≤ n) (hp : p.Prime) :
    |vp p a - vp p b| ≤ (Nat.log p n:ℤ) := by
  have aa := vp_bound ha la hp
  have bb := vp_bound hb lb hp
  unfold vp
  rw [abs_le]
  omega

private theorem row_bounds {r : Raw} {p : ℕ} (ord : Ordered r) (hp : p.Prime) :
    |dy r p| ≤ (Nat.log p (A r):ℤ) ∧ |dz r p| ≤ (Nat.log p (A r):ℤ) := by
  obtain ⟨_,hv,hc,_,hb,hw,_,lb,lw,_,lv,lc⟩ := range_counts ord
  exact ⟨diff_bound hv hb lv lb hp, diff_bound hw hc lw lc hp⟩

theorem cofactor_height {r : Raw} {p q : ℕ} (ord : Ordered r) (rank : RankTwo r p q) :
    (tx r p q).natAbs ≤ 2 * Nat.log 2 (A r) * Nat.log 3 (A r) := by
  have pq : p ≠ q := by
    rintro rfl
    rcases rank.nonzero with h | h | h <;> apply h <;> simp only [tx,ty,tz] <;> ring
  have ⟨yp,zp⟩ := row_bounds ord rank.prime_p
  have ⟨yq,zq⟩ := row_bounds ord rank.prime_q
  have ap := (abs_mul (dy r p) (dz r q)).trans_le
    (mul_le_mul yp zq (abs_nonneg _) (by positivity))
  have aq := (abs_mul (dz r p) (dy r q)).trans_le
    (mul_le_mul zp yq (abs_nonneg _) (by positivity))
  have h : (tx r p q).natAbs ≤ 2*Nat.log p (A r)*Nat.log q (A r) := by
    have h₀ := (abs_sub (dy r p*dz r q) (dz r p*dy r q)).trans (add_le_add ap aq)
    change |tx r p q| ≤ _ at h₀
    rw [← Int.natCast_natAbs] at h₀
    have h₁ : ((tx r p q).natAbs:ℤ) ≤ 2*(Nat.log p (A r):ℤ)*(Nat.log q (A r):ℤ) := by
      linarith
    exact_mod_cast h₁
  apply h.trans
  have hp := rank.prime_p.two_le
  have hq := rank.prime_q.two_le
  by_cases hh : 3 ≤ q
  · exact Nat.mul_le_mul (Nat.mul_le_mul_left 2 (Nat.log_anti_left (by decide) hp))
      (Nat.log_anti_left (by decide) hh)
  · have h3 : 3 ≤ p := by omega
    calc 2*Nat.log p (A r)*Nat.log q (A r) = 2*Nat.log q (A r)*Nat.log p (A r) := by ring
         _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_left 2 (Nat.log_anti_left (by decide) hq))
                    (Nat.log_anti_left (by decide) h3)

theorem raw_height_minor {r : Raw} {s : Arms} {p q : ℕ}
    (ord : Ordered r) (prim : Primitive r) (eq : EqualProduct r)
    (rank : RankTwo r p q) (cls : CentralClass r s) :
    3*A r < 20*(tx r p q).natAbs := by
  have gp := leaves_geometric s ord eq (center_tangent ord eq rank cls)
  have boundG := G_le_five s prim gp
  have dv := center_divides_cofactor ord eq rank cls
  obtain ⟨cx,_,_,_,_,_,AtoX⟩ := center_leaf_range ord s
  have ng : 0 < G r s := Nat.pos_of_dvd_of_pos (G_divides r s).1 cx
  have ntx := (tangent_proportions ord eq rank cls).1
  have le := Nat.le_of_dvd (Nat.mul_pos (Int.natAbs_pos.mpr ntx) ng) dv
  have bound := le.trans (Nat.mul_le_mul_left (tx r p q).natAbs boundG)
  omega

theorem raw_height {r : Raw} {s : Arms} {p q : ℕ}
    (ord : Ordered r) (prim : Primitive r) (eq : EqualProduct r)
    (rank : RankTwo r p q) (cls : CentralClass r s) :
    3*A r < 40*Nat.log 2 (A r)*Nat.log 3 (A r) := by
  have h := raw_height_minor ord prim eq rank cls
  have k := cofactor_height ord rank
  nlinarith

private theorem doubling (i : ℕ) (hi : 11 ≤ i) : 40*i^2 ≤ 3*2^i := by
  induction i,hi using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have step : 40*(k+1)^2 ≤ 2*(40*k^2) := by
      obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hk
      ring_nf
      omega
    calc 40*(k+1)^2 ≤ 2*(40*k^2) := step
         _ ≤ 2*(3*2^k) := Nat.mul_le_mul_left 2 ih
         _ = 3*2^(k+1) := by rw [pow_succ]; ring

theorem integer_ceiling {n : ℕ} (hn : 0 < n) (h : 3*n < 40*Nat.log 2 n*Nat.log 3 n) :
    n ≤ 599 := by
  have hL : Nat.log 3 n ≤ Nat.log 2 n := Nat.log_anti_left (by decide) (by decide)
  have lb := Nat.pow_log_le_self 2 hn.ne'
  have hb : Nat.log 2 n ≤ 10 := by
    by_contra! large
    have hh := doubling _ large
    have repl := Nat.mul_le_mul_left (40*Nat.log 2 n) hL
    rw [pow_two] at hh
    nlinarith
  have bound₁ : n < 2048 := Nat.lt_pow_of_log_lt (b := 2) (x := 11) (by decide) (by omega)
  have t₁ : Nat.log 3 n ≤ 6 := by
    have hpow : n < 3^7 := by norm_num; omega
    have hh := (Nat.log_lt_iff_lt_pow (b := 3) (x := 7) (by decide) hn.ne').mpr hpow
    omega
  have n₁ := Nat.mul_le_mul (Nat.mul_le_mul_left 40 hb) t₁
  have bound₂ : n < 800 := by omega
  have b₂ : Nat.log 2 n ≤ 9 := by
    have hpow : n < 2^10 := by norm_num; omega
    have hh := (Nat.log_lt_iff_lt_pow (b := 2) (x := 10) (by decide) hn.ne').mpr hpow
    omega
  have n₂ := Nat.mul_le_mul (Nat.mul_le_mul_left 40 b₂) t₁
  have bound₃ : n < 720 := by omega
  have t₂ : Nat.log 3 n ≤ 5 := by
    have hpow : n < 3^6 := by norm_num; omega
    have hh := (Nat.log_lt_iff_lt_pow (b := 3) (x := 6) (by decide) hn.ne').mpr hpow
    omega
  have n₃ := Nat.mul_le_mul (Nat.mul_le_mul_left 40 b₂) t₂
  omega

theorem star_height {r : Raw} {s : Arms} {p q : ℕ}
    (ord : Ordered r) (prim : Primitive r) (eq : EqualProduct r)
    (rank : RankTwo r p q) (cls : CentralClass r s) : A r ≤ 599 :=
  integer_ceiling (range_counts ord).2.2.2.1 (raw_height ord prim eq rank cls)

end Vierstern
