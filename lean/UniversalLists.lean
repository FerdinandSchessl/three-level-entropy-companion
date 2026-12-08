import ListenWald
import Mathlib.Data.Nat.Prime.Defs

/-! Certificates at the strict raw height A < 2^149. Profile generation takes
the largest permitted integer A and the bound on endpoint 2-adic exponents.
Every odd F is at least three; F^s divides h ≤ 148, so s ≤ 4. -/
namespace UniversalLists

set_option maxHeartbeats 0
set_option maxRecDepth 20000

def profiles := ListenWald.profilesUpTo (2^149-1) 148
def result := ListenWald.computeAt profiles 148

def table : List (List Nat) :=
  [[], [2,11,21,23,26,31,33,66], [68],
    [3,7,8,11,20,28,35,45,48,49,72,105,131,146,168], [], [5,8,25,46,49,55,59,65,70,105,136],
    [18,23,66,84], [16,24,36,64,73,82], []]

theorem profile_count : profiles.length = 63 := by decide +kernel
theorem table_computed : result.listen = table := by decide +kernel
theorem singleton_computed : result.einzeln = ListenWald.einzelfaelle := by decide +kernel

theorem certificate :
    (∀ x ∈ result.listen[3]!, x ∉ result.listen[6]!) ∧
    (∀ x ∈ result.listen[1]!, x ∉ result.listen[7]!) ∧
    (∀ x ∈ result.listen[2]!, x ∉ result.listen[5]!) ∧
    (∀ e ∈ result.einzeln, e.2.2.2.1 ≠ e.2.2.2.2) := by
  rw [table_computed, singleton_computed]
  decide +kernel

def oddPrimes := (List.range 298).filter fun p => decide (2 < p ∧ Nat.Prime p)

theorem prime_square_test :
    oddPrimes.length = 61 ∧
    ∀ p ∈ oddPrimes, 2^(p-1) % (p*p) ≠ 1 := by decide +kernel

#print axioms profile_count
#print axioms table_computed
#print axioms singleton_computed
#print axioms certificate
#print axioms prime_square_test
end UniversalLists
