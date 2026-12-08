import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic

/-! Prime-square congruences for three selected endpoints. -/
namespace Sechsklassen.Wieferich

private theorem pjunit {p n : ℕ} (hp : p.Prime) (hn : ¬ p ∣ n) :
    IsUnit (n : ZMod (p^2)) :=
  (ZMod.isUnit_iff_coprime _ _).mpr ((hp.coprime_iff_not_dvd.mpr hn).symm.pow_right 2)

private theorem euler {p n : ℕ} (hp : p.Prime) (hn : ¬ p ∣ n) :
    ((n : ZMod (p^2))^p)^(p-1)=1 := by
  have cop := (hp.coprime_iff_not_dvd.mpr hn).symm.pow_right 2
  have eq := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (Nat.ModEq.pow_totient cop)
  push_cast at eq
  rw [←pow_mul]
  simpa only [Nat.totient_prime_pow_succ hp 1,pow_one] using eq

private theorem kurz {p u d J Lx Ly Lz : ℕ} (hp : p.Prime) (ju : ¬p∣J)
    (outer : Lx*Lz=J*u^p) (middle : Ly^2=J*d^p)
    (geo : (4*(Lx:ZMod (p^2))*Lz=(Ly:ZMod (p^2))^2) ∨
            (4*(Lx:ZMod (p^2))*Lz=-(Ly:ZMod (p^2))^2)) :
    (4*(u:ZMod (p^2))^p=(d:ZMod (p^2))^p) ∨
    (4*(u:ZMod (p^2))^p=-(d:ZMod (p^2))^p) := by
  let R := ZMod (p^2)
  have ex : (Lx:R)*Lz=J*(u:R)^p := by simpa using congrArg (fun z : ℕ => (z:R)) outer
  have ey : (Ly:R)^2=J*(d:R)^p := by simpa using congrArg (fun z : ℕ => (z:R)) middle
  obtain ⟨j,e⟩ := pjunit hp ju
  have cancel (x y : R) (h : (J:R)*x=(J:R)*y) : x=y := by
    rw [←e] at h
    exact (j.isUnit.mul_right_inj).mp h
  rcases geo with g|g
  · left
    apply cancel
    calc
      _ = 4*((J:R)*(u:R)^p) := by ring
      _ = _ := by rw [←ex,←ey]; simpa [mul_assoc] using g
  · right
    apply cancel
    calc
      _ = 4*((J:R)*(u:R)^p) := by ring
      _ = _ := by rw [←ex,mul_neg,←ey]; simpa [mul_assoc] using g

theorem vierer {p u d J Lx Ly Lz : ℕ} (hp : p.Prime) (odd : 2<p)
    (ju : ¬p∣J) (uu : ¬p∣u) (du : ¬p∣d)
    (outer : Lx*Lz=J*u^p) (middle : Ly^2=J*d^p)
    (geo : (4*(Lx:ZMod (p^2))*Lz=(Ly:ZMod (p^2))^2) ∨
            (4*(Lx:ZMod (p^2))*Lz=-(Ly:ZMod (p^2))^2)) :
    (4:ZMod (p^2))^(p-1)=1 := by
  have par := Nat.Prime.odd_of_ne_two hp (by omega)
  have ev : Even (p-1) := by obtain ⟨k,h⟩ := par; exact ⟨k,by omega⟩
  rcases kurz hp ju outer middle geo with h|h
  · have eq := congrArg (fun z : ZMod (p^2) => z^(p-1)) h
    change (4*(u:ZMod (p^2))^p)^(p-1)=((d:ZMod (p^2))^p)^(p-1) at eq
    simpa only [mul_pow,euler hp uu,euler hp du,mul_one] using eq
  · have eq := congrArg (fun z : ZMod (p^2) => z^(p-1)) h
    change (4*(u:ZMod (p^2))^p)^(p-1)=(-(d:ZMod (p^2))^p)^(p-1) at eq
    simpa only [mul_pow,ev.neg_pow,euler hp uu,euler hp du,mul_one] using eq

private theorem tabelle : ∀ i : Fin 262, (2 < i.val) → Nat.Prime i.val →
    4^(i.val-1) % (i.val^2) ≠ 1 := by decide +kernel

theorem ende {p u d J Lx Ly Lz : ℕ} (hp : p.Prime) (odd : 2<p) (cap : p≤261)
    (ju : ¬p∣J) (uu : ¬p∣u) (du : ¬p∣d)
    (outer : Lx*Lz=J*u^p) (middle : Ly^2=J*d^p)
    (geo : (4*(Lx:ZMod (p^2))*Lz=(Ly:ZMod (p^2))^2) ∨
            (4*(Lx:ZMod (p^2))*Lz=-(Ly:ZMod (p^2))^2)) : False := by
  have h := vierer hp odd ju uu du outer middle geo
  have eq := (ZMod.natCast_eq_natCast_iff' (4^(p-1)) 1 (p^2)).mp (by simpa using h)
  have sq : 1<p^2 := by nlinarith
  exact tabelle ⟨p,by omega⟩ odd hp (by simpa [Nat.mod_eq_of_lt sq] using eq)

private theorem beide_eins {p : ℕ} (odd : 2<p)
    (w : (4:ZMod (p^2))=1 ∨ (4:ZMod (p^2))= -1) : False := by
  have large : 5<p^2 := by nlinarith
  rcases w with pos|neg
  · have eq := (ZMod.natCast_eq_natCast_iff' 4 1 (p^2)).mp (by simpa using pos)
    rw [Nat.mod_eq_of_lt (by omega : 4<p^2),Nat.mod_eq_of_lt (by omega : 1<p^2)] at eq
    omega
  · have zero : ((5:ℕ):ZMod (p^2))=0 := by
      push_cast
      linear_combination neg
    have le := Nat.le_of_dvd (by decide : 0<5) ((ZMod.natCast_eq_zero_iff 5 (p^2)).mp zero)
    omega

set_option exponentiation.threshold 512 in

theorem ende_aus_hoehe {p u d J Lx Ly Lz H : ℕ} (hp : p.Prime) (odd : 2<p)
    (hh : H<2^131) (hx : Lx≤H) (hy : Ly≤H) (hz : Lz≤H)
    (ju : ¬p∣J) (uu : ¬p∣u) (du : ¬p∣d)
    (outer : Lx*Lz=J*u^p) (middle : Ly^2=J*d^p)
    (geo : (4*(Lx:ZMod (p^2))*Lz=(Ly:ZMod (p^2))^2) ∨
            (4*(Lx:ZMod (p^2))*Lz=-(Ly:ZMod (p^2))^2)) : False := by
  by_cases cap : p≤261
  · exact ende hp odd cap ju uu du outer middle geo
  have jp : 0<J := Nat.pos_of_ne_zero (fun e => ju (e ▸ dvd_zero _))
  have hs : H^2 < 2^262 := by
    calc
      _ < (2^131)^2 := Nat.pow_lt_pow_left hh (by decide)
      _ = _ := by decide
  have maxu : u^p<2^262 :=
    (Nat.le_mul_of_pos_left _ jp).trans_lt (outer ▸ (Nat.mul_le_mul hx hz).trans_lt (by simpa [pow_two] using hs))
  have maxd : d^p<2^262 :=
    (Nat.le_mul_of_pos_left _ jp).trans_lt (middle ▸ (Nat.pow_le_pow_left hy 2).trans_lt hs)
  have one (n : ℕ) (nz : ¬p∣n) (bound : n^p<2^262) : n=1 := by
    have np : 0<n := Nat.pos_of_ne_zero (fun e => nz (e ▸ dvd_zero _))
    by_contra no
    have start := Nat.pow_le_pow_right (by decide : 0<2) (show 262≤p by omega)
    exact (Nat.not_le_of_gt bound) (start.trans (Nat.pow_le_pow_left (by omega : 2≤n) p))
  rcases kurz hp ju outer middle geo with pos|neg
  · apply beide_eins odd (Or.inl ?_)
    simpa [one u uu maxu,one d du maxd] using pos
  · apply beide_eins odd (Or.inr ?_)
    simpa [one u uu maxu,one d du maxd] using neg

#print axioms vierer
#print axioms ende
#print axioms ende_aus_hoehe

end Sechsklassen.Wieferich
