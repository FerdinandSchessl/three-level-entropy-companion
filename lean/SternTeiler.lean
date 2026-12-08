import SternRoh

/-! Common divisors for endpoints in different classes. -/
namespace Vierstern

private theorem center_dvd_iff (d lo t : ℕ) (up : Bool) (ht : d ∣ t) :
    d ∣ center up lo (lo+t) ↔ d ∣ lo := by
  cases up
  · rfl
  · exact Nat.dvd_add_left ht

theorem G_divides (r : Raw) (s : Arms) :
    G r s ∣ X r s ∧ G r s ∣ Y r s ∧ G r s ∣ Z r s :=
  ⟨(Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _),
   (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _),
   Nat.gcd_dvd_right _ _⟩

theorem primitive_coprime_step {r : Raw} (s : Arms) (prim : Primitive r) :
    (G r s).Coprime r.t := by
  let d := Nat.gcd (G r s) r.t
  have g : d ∣ G r s := Nat.gcd_dvd_left _ _
  have t : d ∣ r.t := Nat.gcd_dvd_right _ _
  have t₂ : d ∣ 2*r.t := dvd_mul_of_dvd_right t 2
  obtain ⟨x,y,z⟩ := G_divides r s
  have da := (center_dvd_iff d r.a r.t s.x t).mp (g.trans x)
  have dv := (center_dvd_iff d r.v (2*r.t) s.y t₂).mp (g.trans y)
  have dc := (center_dvd_iff d r.c r.t s.z t).mp (g.trans z)
  have db : d ∣ b r := dvd_add dv t₂
  have all := Nat.dvd_gcd (Nat.dvd_gcd da db) (Nat.dvd_gcd dc t)
  unfold Primitive at prim
  rw [prim] at all
  exact Nat.dvd_one.mp all

private def eps (up : Bool) : ℤ := if up then -1 else 1
def smallDivisor (s : Arms) : ℕ := if s.x = s.z then 3 else 5

private theorem arm_leaf (lo t : ℕ) (up : Bool) :
    (leaf up lo (lo+t):ℤ) = (center up lo (lo+t):ℤ) + eps up * t := by
  cases up <;> simp [leaf,center,eps]

private theorem divisor_formula (s : Arms) :
    (smallDivisor s:ℤ) = 4 - eps s.x * eps s.z := by
  rcases s with ⟨i,j,k⟩
  cases i <;> cases k <;> norm_num [smallDivisor,eps]

theorem G_dvd_of_geometric {r : Raw} (s : Arms) (prim : Primitive r)
    (gp : Lx r s * Lz r s = (Ly r s)^2) : G r s ∣ smallDivisor s := by
  have cop := primitive_coprime_step s prim
  apply (cop.pow_right 2).dvd_of_dvd_mul_right
  apply Int.natCast_dvd_natCast.mp
  push_cast
  obtain ⟨hx,hy,hz⟩ := G_divides r s
  obtain ⟨i,hi⟩ := hx
  obtain ⟨j,hj⟩ := hy
  obtain ⟨k,hk⟩ := hz
  have hi' : (X r s:ℤ) = (G r s:ℤ)*i := by exact_mod_cast hi
  have hj' : (Y r s:ℤ) = (G r s:ℤ)*j := by exact_mod_cast hj
  have hk' : (Z r s:ℤ) = (G r s:ℤ)*k := by exact_mod_cast hk
  have h : (Lx r s:ℤ)*(Lz r s:ℤ) = (Ly r s:ℤ)^2 := by exact_mod_cast gp
  have lx : (Lx r s:ℤ) = (X r s:ℤ) + eps s.x*r.t := arm_leaf _ _ _
  have lz : (Lz r s:ℤ) = (Z r s:ℤ) + eps s.z*r.t := arm_leaf _ _ _
  have ly : (Ly r s:ℤ) = (Y r s:ℤ) + eps s.y*((2*r.t:ℕ):ℤ) := arm_leaf _ _ _
  have ey : eps s.y^2 = 1 := by cases s.y <;> decide
  rw [lx,ly,lz,hi',hj',hk'] at h
  push_cast at h
  rw [divisor_formula]
  refine ⟨(G r s:ℤ)*((i:ℤ)*k-j^2) + (r.t:ℤ)*(eps s.z*i+eps s.x*k-4*eps s.y*j), ?_⟩
  linear_combination -h - 4*(r.t:ℤ)^2*ey

theorem G_le_five {r : Raw} (s : Arms) (prim : Primitive r)
    (gp : Lx r s * Lz r s = (Ly r s)^2) : G r s ≤ 5 := by
  have h := G_dvd_of_geometric s prim gp
  have pos : 0 < smallDivisor s := by unfold smallDivisor; split <;> decide
  have le : smallDivisor s ≤ 5 := by unfold smallDivisor; split <;> decide
  exact (Nat.le_of_dvd pos h).trans le

end Vierstern
