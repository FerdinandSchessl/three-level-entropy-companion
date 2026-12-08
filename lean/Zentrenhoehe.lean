import Zentralteiler
import SternHoehe

/-! Height estimates for distinct central forms. -/
namespace FuenfAnker
open Vierstern Vierstern.Pfad

structure Centers (r : Raw) (s : Axis → Bool) where
  g : ℕ
  n : ℕ
  d : ℕ
  gp : 0 < g
  np : 0 < n
  dp : 0 < d
  cop : d.Coprime n
  large : selected r s 0 = g*(n+d)
  small : selected r s 2 = g*n

theorem selected_order {r : Raw} (ord : Ordered r) (s : Axis → Bool) :
    selected r s 2 < selected r s 0 ∧ 3*A r < 4*selected r s 0 := by
  obtain ⟨ht,hc,hv,ha⟩ := ord
  unfold w at hv
  unfold b at ha
  cases i : s 0 <;> cases j : s 2 <;> simp [selected,rawValue,A,w,i,j] <;> omega

theorem centers_exist {r : Raw} (ord : Ordered r) (s : Axis → Bool) :
    Nonempty (Centers r s) := by
  have zp := raw_pos ord (⟨2,s 2⟩ : Endpoint)
  change 0 < selected r s 2 at zp
  obtain ⟨g,m,n,gp,cop,hx,hz⟩ := Nat.exists_coprime' (Nat.gcd_pos_of_pos_right (selected r s 0) zp)
  rw [Nat.mul_comm m g] at hx
  rw [Nat.mul_comm n g] at hz
  have lt := (selected_order ord s).1
  rw [hx,hz] at lt
  have nm : n < m := (Nat.mul_lt_mul_left gp).mp lt
  have mn : n+(m-n)=m := by omega
  refine ⟨⟨g,n,m-n,gp,?_,by omega,(Nat.coprime_sub_self_left nm.le).mpr cop,?_,hz⟩⟩
  · rw [hz] at zp
    by_contra! bad
    rw [show n=0 by omega,Nat.mul_zero] at zp
    omega
  · rw [mn,hx]

theorem ordinary_numbers {p g n d : ℕ} (prime : p.Prime) (hg : 0 < g) (hn : 0 < n)
    (hd : 0 < d) (cop : d.Coprime n) (lg : p ∣ g)
    (bal : g*(n+d) * (g*(n+d)).factorization p = g*n * (g*n).factorization p) :
    p ∣ n ∧ d * g.factorization p = n * n.factorization p ∧ d ∣ n.factorization p := by
  have mp : 0 < n+d := by omega
  simp only [Nat.factorization_mul hg.ne' mp.ne',Nat.factorization_mul hg.ne' hn.ne',
    Finsupp.add_apply,Nat.mul_assoc] at bal
  have h := Nat.eq_of_mul_eq_mul_left hg bal
  have pos := prime.factorization_pos_of_dvd hg.ne' lg
  have np : p ∣ n := by
    by_contra bad
    simp only [Nat.factorization_eq_zero_of_not_dvd bad,Nat.add_zero] at h
    have strict := Nat.mul_lt_mul_of_pos_right (show n < n+d by omega) pos
    have weak := Nat.mul_le_mul_left (n+d) (Nat.le_add_right (g.factorization p) ((n+d).factorization p))
    omega
  have cm : (n+d).Coprime n := by
    simpa only [Nat.add_comm d n] using (Nat.coprime_add_self_left (m:=d) (n:=n)).mpr cop
  have notm : ¬p ∣ n+d := fun hpm => Nat.not_coprime_of_dvd_of_dvd prime.one_lt hpm np cm
  rw [Nat.factorization_eq_zero_of_not_dvd notm,Nat.add_zero] at h
  have ex : d*g.factorization p = n*n.factorization p := by nlinarith only [h]
  refine ⟨np,ex,cop.dvd_mul_left.mp ?_⟩
  rw [← ex]
  exact Nat.dvd_mul_right _ _

theorem center_profile {r : Raw} {p q : ℕ} (ord : Ordered r) (prim : Primitive r)
    (eq : EqualProduct r) (rank : RankTwo r p q) (s : Axis → Bool)
    (join : SameClass r ⟨0,s 0⟩ ⟨2,s 2⟩) (sep : middle_separate r s) (c : Centers r s)
    {l : ℕ} (prime : l.Prime) (lg : l ∣ c.g) :
    (s 0 ≠ s 2 ∧ l ∣ c.n ∧ c.d * c.g.factorization l = c.n * c.n.factorization l ∧
        c.d ∣ c.n.factorization l) ∨
    (l = 2 ∧ c.g.factorization l = 1) := by
  have x : l ∣ selected r s 0 := c.large ▸ dvd_mul_of_dvd_left lg _
  have z : l ∣ selected r s 2 := c.small ▸ dvd_mul_of_dvd_left lg _
  by_cases v : l ∣ r.v
  · right
    obtain ⟨h2,n4⟩ := exceptional_center_prime ord prim eq rank s join sep prime x z v
    subst l
    have pos := prime.factorization_pos_of_dvd c.gp.ne' lg
    have bd : c.g.factorization 2 < 2 := by
      by_contra! many
      have four : 4 ∣ c.g := (prime.pow_dvd_iff_le_factorization c.gp.ne').mpr many
      exact n4 ⟨c.large ▸ dvd_mul_of_dvd_left four _,c.small ▸ dvd_mul_of_dvd_left four _⟩
    exact ⟨rfl,by omega⟩
  · left
    obtain ⟨bits,bal⟩ := ordinary_center_prime ord prim eq rank s join sep prime x z v
    rw [c.large,c.small] at bal
    exact ⟨bits,ordinary_numbers prime c.gp c.np c.dp c.cop lg bal⟩

private theorem two_factor (l : ℕ) (hl : l = 2) : (2:ℕ).factorization l = 1 := by
  subst l
  exact Nat.Prime.factorization_self (by decide : Nat.Prime 2)

theorem large_center_reduction {r : Raw} {p q : ℕ} (ord : Ordered r) (prim : Primitive r)
    (eq : EqualProduct r) (rank : RankTwo r p q) (s : Axis → Bool)
    (join : SameClass r ⟨0,s 0⟩ ⟨2,s 2⟩) (sep : middle_separate r s) (c : Centers r s)
    (large : 2 < c.g) :
    s 0 ≠ s 2 ∧ 2^c.d ≤ c.n ∧ (3*A r)^c.d ≤ (8*(c.n+c.d))^c.d*c.n^c.n := by
  have profile := fun {l : ℕ} (h : l.Prime) (d : l ∣ c.g) => center_profile ord prim eq rank s join sep c h d
  have exists_ordinary : ∃ l, l.Prime ∧ l ∣ c.g ∧ ¬(l = 2 ∧ c.g.factorization l = 1) := by
    by_contra! only
    have dvd := (Nat.factorization_prime_le_iff_dvd c.gp.ne' (by decide : (2:ℕ) ≠ 0)).mp fun l lp => by
      by_cases lg : l ∣ c.g
      · obtain ⟨e,v⟩ := only l lp lg
        rw [two_factor l e,v]
      · simp [Nat.factorization_eq_zero_of_not_dvd lg]
    exact large.not_ge (Nat.le_of_dvd (by decide) dvd)
  obtain ⟨l,lp,lg,noexception⟩ := exists_ordinary
  obtain ⟨bits,ln,_,div⟩ := (profile lp lg).resolve_right noexception
  have expo := Nat.le_of_dvd (lp.factorization_pos_of_dvd c.np.ne' ln) div
  have powN := (lp.pow_dvd_iff_le_factorization c.np.ne').mpr expo
  refine ⟨bits,(Nat.pow_le_pow_left lp.two_le c.d).trans (Nat.le_of_dvd c.np powN),?_⟩
  have cap : c.g^c.d ∣ 2^c.d*c.n^c.n := by
    apply (Nat.factorization_prime_le_iff_dvd (pow_ne_zero _ c.gp.ne')
      (mul_ne_zero (pow_ne_zero _ (by decide : (2:ℕ) ≠ 0)) (pow_ne_zero _ c.np.ne'))).mp
    intro l lp
    simp only [Nat.factorization_mul (pow_ne_zero _ (by decide : (2:ℕ) ≠ 0)) (pow_ne_zero _ c.np.ne'),
      Nat.factorization_pow,Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul]
    by_cases lg : l ∣ c.g
    · rcases profile lp lg with ⟨_,_,v,_⟩ | ⟨e,v⟩
      · omega
      · rw [v,two_factor l e]
        omega
    · simp [Nat.factorization_eq_zero_of_not_dvd lg]
  have raw := (selected_order ord s).2
  rw [c.large] at raw
  have capLe := Nat.le_of_dvd (Nat.mul_pos (Nat.pow_pos (by decide : 0 < 2)) (Nat.pow_pos c.np)) cap
  calc
    (3*A r)^c.d ≤ (4*(c.g*(c.n+c.d)))^c.d := Nat.pow_le_pow_left raw.le _
    _ = (4*(c.n+c.d))^c.d * c.g^c.d := by rw [← mul_pow]; congr 1; ring
    _ ≤ (4*(c.n+c.d))^c.d * (2^c.d*c.n^c.n) := Nat.mul_le_mul_left _ capLe
    _ = (8*(c.n+c.d))^c.d*c.n^c.n := by rw [← mul_assoc,← mul_pow]; congr 2; ring

private theorem logarithmic_cap {A : ℕ} (h : 0 < A) (size : 3*A < 16*Nat.log 2 A*Nat.log 3 A) :
    A ≤ 149 := by
  have doubling (i : ℕ) (hi : 9 ≤ i) : 16*i^2 ≤ 3*2^i := by
    induction i,hi using Nat.le_induction with
    | base => decide
    | succ i hi ih =>
      have step : 16*(i+1)^2 ≤ 2*(16*i^2) := by
        obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hi
        ring_nf
        omega
      calc 16*(i+1)^2 ≤ 2*(16*i^2) := step
           _ ≤ 2*(3*2^i) := Nat.mul_le_mul_left 2 ih
           _ = 3*2^(i+1) := by rw [pow_succ]; ring
  have cmp : Nat.log 3 A ≤ Nat.log 2 A := Nat.log_anti_left (by decide) (by decide)
  have lb := Nat.pow_log_le_self 2 h.ne'
  have B : Nat.log 2 A ≤ 8 := by
    by_contra! huge
    have d := doubling _ huge
    have b := Nat.mul_le_mul_left (16*Nat.log 2 A) cmp
    rw [pow_two] at d
    nlinarith only [b,d,lb,size]
  have raw : A < 512 := Nat.lt_pow_of_log_lt (b:=2) (x:=9) (by decide) (by omega)
  have b3 : Nat.log 3 A ≤ 5 := by
    have hh := (Nat.log_lt_iff_lt_pow (b:=3) (x:=6) (by decide) h.ne').mpr (by omega : A < 3^6)
    omega
  have co := Nat.mul_le_mul (Nat.mul_le_mul_left 16 B) b3
  have raw2 : A ≤ 213 := by omega
  have b2s : Nat.log 2 A < 8 :=
    (Nat.log_lt_iff_lt_pow (b:=2) (x:=8) (by decide) h.ne').mpr (by omega)
  have b3s : Nat.log 3 A < 5 :=
    (Nat.log_lt_iff_lt_pow (b:=3) (x:=5) (by decide) h.ne').mpr (by omega)
  have co2 := Nat.mul_le_mul (Nat.mul_le_mul_left 16 (show Nat.log 2 A ≤ 7 by omega))
    (show Nat.log 3 A ≤ 4 by omega)
  omega

theorem small_center_reduction {r : Raw} {p q : ℕ} (ord : Ordered r)
    (eq : EqualProduct r) (rank : RankTwo r p q) (s : Axis → Bool)
    (join : SameClass r ⟨0,s 0⟩ ⟨2,s 2⟩) (c : Centers r s)
    (small : c.g ≤ 2) : A r ≤ 149 := by
  obtain ⟨Y,x,z,_⟩ := middle_anchor ord eq rank s join
  have xp := raw_pos ord (⟨0,s 0⟩ : Endpoint)
  change 0 < selected r s 0 at xp
  have nonzero : tx r p q ≠ 0 := by
    intro zero
    rw [zero,Int.cast_zero,mul_zero] at x
    exact xp.ne' (by exact_mod_cast x)
  have cross : (selected r s 0:ℚ)*(tz r p q:ℚ) = (selected r s 2:ℚ)*(tx r p q:ℚ) := by
    rw [x,z]; ring
  have H : (selected r s 0:ℤ)*tz r p q = (selected r s 2:ℤ)*tx r p q := by exact_mod_cast cross
  have vals := congrArg Int.natAbs H
  simp only [Int.natAbs_mul,Int.natAbs_natCast,c.large,c.small,Nat.mul_assoc] at vals
  have cancel := Nat.eq_of_mul_eq_mul_left c.gp vals
  have cm : (c.n+c.d).Coprime c.n := by
    simpa only [Nat.add_comm c.d c.n] using (Nat.coprime_add_self_left (m:=c.d) (n:=c.n)).mpr c.cop
  have hd : c.n+c.d ∣ (tx r p q).natAbs := cm.dvd_mul_left.mp ⟨_,cancel.symm⟩
  have co := (Nat.le_of_dvd (Int.natAbs_pos.mpr nonzero) hd).trans (cofactor_height ord rank)
  have raw := (selected_order ord s).2
  rw [c.large] at raw
  have bound := Nat.mul_le_mul small co
  apply logarithmic_cap (range_counts ord).2.2.2.1
  nlinarith only [raw,bound]

#print axioms centers_exist
#print axioms large_center_reduction
#print axioms small_center_reduction
end FuenfAnker
