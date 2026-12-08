import Mathlib.Tactic

/-! Divisibility in the integral kernel lattice. -/
namespace SchrittGitter

theorem minor_mal_koordinate {N : Fin 4 → ℕ} {P Q : Fin 4 → ℤ} {g : ℕ}
    (hp : P 0*N 0 + P 1*N 1 + P 2*N 2 + P 3*N 3=0)
    (hq : Q 0*N 0 + Q 1*N 1 + Q 2*N 2 + Q 3*N 3=0)
    (h0 : g∣N 0) (h1 : g∣N 1) (i : Fin 4) :
    g ∣ (P 2*Q 3-Q 2*P 3).natAbs * N i := by
  let d := P 2*Q 3-Q 2*P 3
  have a : (g:ℤ)∣(N 0:ℤ) := by exact_mod_cast h0
  have b : (g:ℤ)∣(N 1:ℤ) := by exact_mod_cast h1
  have h2 : d*(N 2:ℤ)=(Q 0*P 3-P 0*Q 3)*N 0+(Q 1*P 3-P 1*Q 3)*N 1 := by
    dsimp [d]
    linear_combination Q 3*hp-P 3*hq
  have h3 : d*(N 3:ℤ)=(P 0*Q 2-Q 0*P 2)*N 0+(P 1*Q 2-Q 1*P 2)*N 1 := by
    dsimp [d]
    linear_combination P 2*hq-Q 2*hp
  have divs : (g:ℤ)∣d*(N i:ℤ) := by
    fin_cases i
    · exact dvd_mul_of_dvd_right a d
    · exact dvd_mul_of_dvd_right b d
    · change (g:ℤ) ∣ d*(N 2:ℤ)
      rw [h2]
      exact dvd_add (dvd_mul_of_dvd_right a _) (dvd_mul_of_dvd_right b _)
    · change (g:ℤ) ∣ d*(N 3:ℤ)
      rw [h3]
      exact dvd_add (dvd_mul_of_dvd_right a _) (dvd_mul_of_dvd_right b _)
  have dn := Int.natAbs_dvd_natAbs.mpr divs
  simpa only [Int.natAbs_mul,Int.natAbs_natCast] using dn

theorem teilt_minor {N : Fin 4 → ℕ} {P Q : Fin 4 → ℤ} {g : ℕ}
    (hp : P 0*N 0 + P 1*N 1 + P 2*N 2 + P 3*N 3=0)
    (hq : Q 0*N 0 + Q 1*N 1 + Q 2*N 2 + Q 3*N 3=0)
    (h0 : g∣N 0) (h1 : g∣N 1)
    (pr : Nat.gcd (Nat.gcd (N 0) (N 1)) (Nat.gcd (N 2) (N 3))=1) :
    g∣(P 2*Q 3-Q 2*P 3).natAbs := by
  let d := (P 2*Q 3-Q 2*P 3).natAbs
  have all (i : Fin 4) : g∣d*N i := minor_mal_koordinate hp hq h0 h1 i
  have both := Nat.dvd_gcd (Nat.dvd_gcd (all 0) (all 1)) (Nat.dvd_gcd (all 2) (all 3))
  simpa only [Nat.gcd_mul_left,pr,mul_one] using both

#print axioms minor_mal_koordinate
#print axioms teilt_minor
end SchrittGitter
