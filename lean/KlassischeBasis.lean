import WieferichDreieck
import Mathlib.Tactic

/-! Elementary prime and divisibility operations for positive integers. -/
namespace Sechs.Wieferich

theorem zwei_aus_vier {p : ℕ} (hp : p.Prime) (odd : 2<p)
    (vier : (4:ZMod (p^2))^(p-1)=1) : (2:ZMod (p^2))^(p-1)=1 := by
  letI : Fact p.Prime := ⟨hp⟩
  let b : ℕ := 2^(p-1)
  have no2 : ¬p∣2 := fun h => (Nat.not_le_of_lt odd) (Nat.le_of_dvd (by decide) h)
  have nz : (2:ZMod p)≠0 := by
    intro w
    exact no2 ((ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using w))
  have bmod : (b:ZMod p)=1 := by
    dsimp [b]
    push_cast
    exact ZMod.pow_card_sub_one_eq_one nz
  have inv : ¬p∣b+1 := by
    intro bad
    have z := (ZMod.natCast_eq_zero_iff _ _).mpr bad
    rw [Nat.cast_add,Nat.cast_one,bmod] at z
    apply nz
    linear_combination z
  have bu : IsUnit ((b:ZMod (p^2))+1) := by
    simpa only [Nat.cast_add,Nat.cast_one] using (ZMod.isUnit_iff_coprime _ _).mpr
      ((hp.coprime_iff_not_dvd.mpr inv).symm.pow_right 2)
  have square : (b:ZMod (p^2))^2=1 := by
    calc
      _ = ((2:ZMod (p^2))^2)^(p-1) := by simp [b,←pow_mul,Nat.mul_comm]
      _ = _ := by convert vier using 2; norm_num
  have back : ((b:ZMod (p^2))-1)*((b:ZMod (p^2))+1)=0*((b:ZMod (p^2))+1) := by
    linear_combination square
  have result := sub_eq_zero.mp (bu.mul_left_inj.mp back)
  simpa [b] using result

private def rest (m : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1%m
  | f+1, e =>
    let z := rest m f (e/2)
    (z*z*(if e%2=0 then 1 else 2))%m

private theorem rest_richtig (m f e : ℕ) (klein : e<2^f) :
    rest m f e=2^e%m := by
  induction f generalizing e with
  | zero =>
    have : e=0 := by simpa using klein
    simp [this,rest]
  | succ f ih =>
    rw [pow_succ] at klein
    have low : e/2<2^f := by omega
    rw [rest,ih (e/2) low]
    by_cases gerade : e%2=0
    · have eq : e=e/2+e/2 := by omega
      simp only [gerade,↓reduceIte,mul_one]
      conv_rhs => rw [eq,pow_add]
      exact (Nat.mul_mod _ _ _).symm
    · have eq : e=e/2+e/2+1 := by omega
      simp only [gerade,↓reduceIte]
      conv_rhs => rw [eq,pow_succ,pow_add]
      exact Nat.ModEq.mul_right 2 (show _ ≡ _ [MOD m] from (Nat.mul_mod _ _ _).symm)

private def geeignet (n : ℕ) : Bool :=
  decide (n≤2 ∨ rest (n^2) 11 (n-1)≠1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem primprobe : (List.range 1093).all geeignet = true := by decide +kernel

theorem untere_primzahl {p : ℕ} (hp : p.Prime) (odd : 2<p)
    (vier : (4:ZMod (p^2))^(p-1)=1) : 1093≤p := by
  by_contra! less
  have two := zwei_aus_vier hp odd vier
  have z := (ZMod.natCast_eq_natCast_iff' (2^(p-1)) 1 (p^2)).mp (by simpa using two)
  have sq : 1<p^2 := by nlinarith
  have passes := List.all_eq_true.mp primprobe p (List.mem_range.mpr less)
  have f : p≤2 ∨ rest (p^2) 11 (p-1)≠1 := of_decide_eq_true passes
  have g := f.resolve_left (by omega)
  rw [rest_richtig (p^2) 11 (p-1) (by norm_num; omega)] at g
  exact g (by simpa [Nat.mod_eq_of_lt sq] using z)

set_option exponentiation.threshold 2048 in
theorem referenz : Nat.Prime 1093 ∧ 2^1092 % 1093^2 = 1 := by decide +kernel

#print axioms zwei_aus_vier
#print axioms untere_primzahl
#print axioms referenz
end Sechs.Wieferich
