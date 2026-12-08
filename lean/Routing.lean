import PrimeParts

/-! Passing from positive raw endpoint counts to the integral path data
used in the prime-support height bound. A route may traverse an edge in
either direction. Acyclicity is unnecessary for the telescoping identity. -/

namespace ThermalRouting

open ThermalPrimeParts

/-- End minus start, with the orientation of the raw ratio hi/lo. -/
def boundary {n : ℕ} (start finish x : Fin n) : ℤ :=
  (if x = finish then 1 else 0) - (if x = start then 1 else 0)

theorem pair_with_boundary {n : ℕ} (f : Fin n → ℤ) (start finish : Fin n) :
    ∑ x, f x * boundary start finish x = f finish - f start := by
  simp [boundary, mul_sub, mul_ite, Finset.sum_sub_distrib]

/-- The normalized value is n/s at each vertex. The raw positive counts
of an edge give exactly the difference of its endpoint valuations. -/
theorem edge_exponent {n₀ n₁ s₀ s₁ lo hi : ℕ}
    (hn₀ : n₀ ≠ 0) (hn₁ : n₁ ≠ 0) (hs₀ : s₀ ≠ 0) (hs₁ : s₁ ≠ 0)
    (hlo : lo ≠ 0) (hhi : hi ≠ 0) (cross : n₁ * s₀ * lo = n₀ * s₁ * hi) (p : ℕ) :
    ratioVal n₁ s₁ p - ratioVal n₀ s₀ p = ratioVal hi lo p := by
  have heq := congrArg (fun z : ℕ => z.factorization p) cross
  simp only [Nat.factorization_mul (mul_ne_zero hn₁ hs₀) hlo,
    Nat.factorization_mul (mul_ne_zero hn₀ hs₁) hhi,
    Nat.factorization_mul hn₁ hs₀, Nat.factorization_mul hn₀ hs₁,
    Finsupp.add_apply] at heq
  unfold ratioVal
  omega

/-- Integer path coefficients suffice when their signed incidence is
the difference of the child's and root's unit vectors. -/
theorem raw_path_exponents {k e : ℕ} (n s : Fin k → ℕ)
    (hn : ∀ x, n x ≠ 0) (hs : ∀ x, s x ≠ 0)
    (tail head child root : Fin e → Fin k) (lo hi : Fin e → ℕ)
    (hlo : ∀ a, lo a ≠ 0) (hhi : ∀ a, hi a ≠ 0)
    (cross : ∀ a, n (head a) * s (tail a) * lo a = n (tail a) * s (head a) * hi a)
    (R : Matrix (Fin e) (Fin e) ℤ)
    (incidence : ∀ j x, ∑ a, boundary (tail a) (head a) x * R a j =
      boundary (root j) (child j) x)
    (j : Fin e) (p : ℕ) :
    ratioVal (n (child j)) (n (root j)) p + ratioVal (s (root j)) (s (child j)) p =
      ∑ a, ratioVal (hi a) (lo a) p * R a j := by
  let f := fun x => ratioVal (n x) (s x) p
  have edge (a : Fin e) : f (head a) - f (tail a) = ratioVal (hi a) (lo a) p :=
    edge_exponent (hn _) (hn _) (hs _) (hs _) (hlo a) (hhi a) (cross a) p
  calc
    _ = f (child j) - f (root j) := by dsimp [f, ratioVal]; omega
    _ = ∑ x, f x * boundary (root j) (child j) x := (pair_with_boundary _ _ _).symm
    _ = ∑ x, f x * ∑ a, boundary (tail a) (head a) x * R a j := by
      simp_rw [incidence j]
    _ = ∑ a, (∑ x, f x * boundary (tail a) (head a) x) * R a j := by
      simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]
      exact Finset.sum_comm
    _ = _ := by simp_rw [pair_with_boundary, edge]

/-- Signed walks in the raw edge orientation. Each constructor extends
a route at its current endpoint. -/
inductive Route {k e : ℕ} (tail head : Fin e → Fin k) : Fin k → Fin k → Type
  | stay (x) : Route tail head x x
  | forward {x} (a) (path : Route tail head x (tail a)) : Route tail head x (head a)
  | backward {x} (a) (path : Route tail head x (head a)) : Route tail head x (tail a)

def Route.coeff {k e : ℕ} {tail head : Fin e → Fin k} {x y : Fin k}
    (path : Route tail head x y) (b : Fin e) : ℤ :=
  match path with
  | .stay _ => 0
  | .forward a rest => rest.coeff b + if b = a then 1 else 0
  | .backward a rest => rest.coeff b - if b = a then 1 else 0

theorem Route.incidence {k e : ℕ} {tail head : Fin e → Fin k} {x y : Fin k}
    (path : Route tail head x y) (z : Fin k) :
    ∑ a, boundary (tail a) (head a) z * path.coeff a = boundary x y z := by
  induction path with
  | stay => simp [Route.coeff, boundary]
  | forward a rest ih =>
    simp only [Route.coeff, mul_add, Finset.sum_add_distrib, ih]
    simp [mul_ite, boundary]
  | backward a rest ih =>
    simp only [Route.coeff, mul_sub, Finset.sum_sub_distrib, ih]
    simp [mul_ite, boundary]

/-- The height bound starting from integer cross-products and actual
root-to-child routes. Distinct-class gcd bounds, the root choice and
the kernel tangent are the arithmetic and combinatorial inputs. -/
theorem forest_height_from_routes {e k A C : ℕ}
    (n s : Fin k → ℕ) (hn : ∀ x, n x ≠ 0) (hs : ∀ x, s x ≠ 0) (hsC : ∀ x, s x ≤ C)
    (hg : ∀ i j, j ≠ i → (n i).gcd (n j) ≤ C)
    (tail head child root : Fin e → Fin k) (injective : Function.Injective child)
    (separate : ∀ i j, root i ≠ child j)
    (hA : A ≠ 0) (hC : C ≠ 0) (large : ∀ i, A < 2 * C * n (child i))
    (marked : Finset (Fin e)) (equalSlope : ∀ j ∈ marked, s (root j) = s (child j))
    (size : k = e + marked.card) (lo hi : Fin e → ℕ)
    (hlo : ∀ a, lo a ≠ 0) (hhi : ∀ a, hi a ≠ 0)
    (cross : ∀ a, n (head a) * s (tail a) * lo a = n (tail a) * s (head a) * hi a)
    (paths : ∀ j, Route tail head (root j) (child j))
    (t : Fin e → ℤ) (nonzero : t ≠ 0)
    (tangent : ∀ p, ∑ a, ratioVal (hi a) (lo a) p * t a = 0) :
    A ≤ 2 * C ^ (3 * e) := by
  let R : Matrix (Fin e) (Fin e) ℤ := fun a j => (paths j).coeff a
  apply forest_height_from_paths n hn hg child root injective separate
    (fun j => s (root j)) (fun j => s (child j))
    (fun _ => hs _) (fun _ => hs _) (fun _ => hsC _) (fun _ => hsC _)
    hA hC large marked equalSlope size lo hi R t nonzero tangent
  exact raw_path_exponents n s hn hs tail head child root lo hi hlo hhi cross R
    (fun j z => (paths j).incidence z)

end ThermalRouting

#print axioms ThermalRouting.forest_height_from_routes
