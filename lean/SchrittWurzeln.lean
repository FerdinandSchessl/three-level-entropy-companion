import Schrittteiler
import Mathlib.Tactic

/-! Extraction of rational powers from divisibility of valuations. -/
namespace FuenfPopulation
open Vierstern

private theorem wurzel_aus_zeilen {x s : ℕ} (xp : 0<x)
    (st : ∀ p : ℕ, s ∣ x.factorization p) : ∃ b, x=b^s := by
  refine ⟨∏ p ∈ x.primeFactors, p^(x.factorization p / s),?_⟩
  calc
    x = ∏ p ∈ x.primeFactors, p^(x.factorization p) :=
      by rw [← Nat.prod_factorization_eq_prod_primeFactors, Nat.factorization_prod_pow_eq_self xp.ne']
    _ = _ := by
      rw [← Finset.prod_pow]
      apply Finset.prod_congr rfl
      intro p _
      rw [← pow_mul,Nat.div_mul_cancel (st p)]

private theorem teilen_nach_kuerzen {x y j s : ℕ} (xp : 0<x) (yp : 0<y) (jp : 0<j)
    (red : x.Coprime y) (h : ∀ p, (s:ℤ) ∣ vp p (j*x)-vp p (j*y)) :
    ∀ p, s ∣ x.factorization p := by
  intro p
  by_cases hpos : x.factorization p=0
  · simp [hpos]
  have pp : p.Prime := by
    by_contra bad
    exact hpos (Nat.factorization_eq_zero_of_not_prime x bad)
  have dx : p ∣ x := pp.dvd_iff_one_le_factorization xp.ne' |>.mpr (by omega)
  have dy : ¬p ∣ y := by
    intro bad
    have h1 := Nat.dvd_gcd dx bad
    rw [show x.gcd y = 1 from red] at h1
    exact pp.not_dvd_one h1
  have V := h p
  simp [vp,Nat.factorization_mul jp.ne' xp.ne',Nat.factorization_mul jp.ne' yp.ne',
    Nat.factorization_eq_zero_of_not_dvd dy] at V
  exact_mod_cast V

theorem gemeinsame_potenz {c w s : ℕ} (hc : 0<c) (cw : c<w)
    (h : ∀ p, (s:ℤ) ∣ vp p w-vp p c) :
    ∃ j B D : ℕ, 0<j ∧ 0<D ∧ D<B ∧ c=j*D^s ∧ w=j*B^s := by
  let j := w.gcd c
  let x := w/j
  let y := c/j
  have hw := hc.trans cw
  have jp : 0<j := Nat.gcd_pos_of_pos_left _ hw
  have wx : w=j*x := (Nat.mul_div_cancel' (Nat.gcd_dvd_left w c)).symm
  have cy : c=j*y := (Nat.mul_div_cancel' (Nat.gcd_dvd_right w c)).symm
  have yp : 0<y := Nat.div_pos (Nat.le_of_dvd hc (Nat.gcd_dvd_right w c)) jp
  have lt : y<x := Nat.lt_of_mul_lt_mul_left (a:=j) (by simpa only [← wx,← cy] using cw)
  have xp := yp.trans lt
  have red : x.Coprime y := Nat.gcd_div_gcd_div_gcd_of_pos_left hw
  have HH : ∀ p, (s:ℤ) ∣ vp p (j*x)-vp p (j*y) := by simpa only [← wx,← cy] using h
  obtain ⟨B,hB⟩ := wurzel_aus_zeilen xp (teilen_nach_kuerzen xp yp jp red HH)
  have H' (p : ℕ) : (s:ℤ) ∣ vp p (j*y)-vp p (j*x) := by
    simpa only [neg_sub] using dvd_neg.mpr (HH p)
  obtain ⟨D,hD⟩ := wurzel_aus_zeilen yp (teilen_nach_kuerzen yp xp jp red.symm H')
  have sp : 0<s := by
    by_contra! hn
    have zs : s=0 := by omega
    simp [zs] at hB hD
    omega
  have Dp : 0<D := by
    by_contra! hn
    have z : D=0 := by omega
    rw [z,Nat.zero_pow sp] at hD
    omega
  have DB : D<B := by
    by_contra! bad
    have := Nat.pow_le_pow_left bad s
    omega
  exact ⟨j,B,D,jp,Dp,DB,cy.trans (by rw [hD]),wx.trans (by rw [hB])⟩

#print axioms gemeinsame_potenz
end FuenfPopulation
