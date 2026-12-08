import FuenfLuecke

/-! A two-edge contradiction from valuation and step equations. -/
namespace Sechsklassen.FuenfLuecke

theorem zweitrefferprofil {g h n s p : ℕ} (g0 : 0<g) (h0 : 0<h) (s0 : 0<s)
    (hn : h+s=n) (cp : h.Coprime n) (pp : p.Prime)
    (hit : 0<(g*n).factorization p)
    (zeile : g*n*(g*n).factorization p=g*h*(g*h).factorization p) :
    ∃ k : ℕ, 0<k ∧ (g*n).factorization p=h*k ∧ (g*h).factorization p=n*k ∧
      p∣h ∧ ¬p∣n ∧ h.factorization p=s*k := by
  have line : n*(g*n).factorization p=h*(g*h).factorization p := by
    apply Nat.eq_of_mul_eq_mul_left g0
    simpa only [Nat.mul_assoc] using zeile
  have div : h∣n*(g*n).factorization p := by rw [line]; exact Nat.dvd_mul_right _ _
  obtain ⟨k,uk⟩ := cp.dvd_of_dvd_mul_left div
  have kp : 0<k := by
    by_contra! a
    have : k=0 := by omega
    simp_all
  have vk : (g*h).factorization p=n*k := by
    apply Nat.eq_of_mul_eq_mul_left h0
    rw [← line,uk]
    ring
  have ug := DFunLike.congr_fun (Nat.factorization_mul g0.ne' (by omega : n≠0)) p
  have vg := DFunLike.congr_fun (Nat.factorization_mul g0.ne' h0.ne') p
  simp only [Finsupp.add_apply] at ug vg
  have higher : h*k<n*k := Nat.mul_lt_mul_of_pos_right (by omega) kp
  have dh := Nat.dvd_of_factorization_pos (show h.factorization p≠0 by omega)
  have dn : ¬p∣n := by
    intro no
    exact pp.not_dvd_one (cp.gcd_eq_one ▸ Nat.dvd_gcd dh no)
  have z := Nat.factorization_eq_zero_of_not_dvd dn
  refine ⟨k,kp,uk,vk,dh,dn,?_⟩
  rw [← hn,Nat.add_mul] at vk
  omega

theorem keine_zwei_kanten {F h n s D i j : ℕ} {U V U' V' t ku kv : ℤ}
    (fh : 3≤F) (odd : Odd F) (hh : 3≤h) (hs : h+s=n) (nh : h<n) (dn : n<2*h)
    (hD : D*F^s=h) (u0 : 0<U) (v0 : 0<V)
    (ratio : h*U=n*V) (stepU : U'=U+ku*t) (stepV : V'=V+kv*t)
    (eu : U'*(F:ℤ)^h=U*2^i) (ev : V'*(F:ℤ)^n=V*2^j)
    (nearU : U<3*U') (nearV : V<3*V')
    (cu : ku=1 ∨ ku= -1 ∨ ku=2 ∨ ku= -2)
    (cv : kv=1 ∨ kv= -1 ∨ kv=2 ∨ kv= -2)
    (one : ku=1 ∨ ku= -1 ∨ kv=1 ∨ kv= -1) : False := by
  let C := kv*n-ku*h
  have nz : C≠0 := by
    dsimp [C]
    rcases cu with rfl|rfl|rfl|rfl <;> rcases cv with rfl|rfl|rfl|rfl <;> omega
  have cap : C.natAbs<5*h := by
    have bound : -(5*(h:ℤ))<C ∧ C<5*h := by
      dsimp [C]
      rcases cu with rfl|rfl|rfl|rfl <;> rcases cv with rfl|rfl|rfl|rfl <;> omega
    omega
  have hDi : (D:ℤ)*(F:ℤ)^s=h := by exact_mod_cast hD
  have fp : 0<(F:ℤ)^h := by positivity
  have fp' : 0<(F:ℤ)^n := by positivity
  have lu : F^h<3*2^i := by
    have z := Int.mul_lt_mul_of_pos_right nearU fp
    have left : U*(F:ℤ)^h<U*(3*2^i) := by linear_combination z + 3*eu
    exact_mod_cast (Int.lt_of_mul_lt_mul_left left (le_of_lt u0))
  have lv : F^n<3*2^j := by
    have z := Int.mul_lt_mul_of_pos_right nearV fp'
    have left : V*(F:ℤ)^n<V*(3*2^j) := by linear_combination z + 3*ev
    exact_mod_cast (Int.lt_of_mul_lt_mul_left left (le_of_lt v0))
  have dfn : (D:ℤ)*(F:ℤ)^n=h*(F:ℤ)^h := by
    rw [← hs,pow_add,← hDi]
    ring
  have line : C*(F:ℤ)^h=(kv*n)*2^i-(ku*D)*2^j := by
    apply mul_right_cancel₀ (ne_of_gt v0)
    calc
      C*(F:ℤ)^h*V = (F:ℤ)^h*((kv*(n*V))-(ku*h)*V) := by dsimp [C]; ring
      _ = (F:ℤ)^h*((kv*(h*U))-(ku*h)*V) := by rw [← ratio]
      _ = (kv*h)*(U'*(F:ℤ)^h)-(ku*h*(F:ℤ)^h)*V' := by rw [stepU,stepV]; ring
      _ = (kv*h)*(U*2^i)-(ku*(D*(F:ℤ)^n))*V' := by rw [eu,dfn]; ring
      _ = (kv*2^i)*(h*U)-(ku*D)*(V'*(F:ℤ)^n) := by ring
      _ = ((kv*n)*2^i-(ku*D)*2^j)*V := by rw [ratio,ev]; ring
  exact kein_ganzzahliges_paar fh odd hh nz cap line lu
    ((Nat.pow_le_pow_right (by omega : 0<F) (Nat.le_of_lt nh)).trans_lt lv)

#print axioms zweitrefferprofil
#print axioms keine_zwei_kanten
end Sechsklassen.FuenfLuecke
