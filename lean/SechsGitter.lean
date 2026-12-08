import SechsMinoren
import GitterTeiler
import ZweiFormen

/-! The raw-height bound from complementary integer minors. -/
namespace SechsNetz.Minoren
open Vierstern Vierstern.Pfad

private theorem primitiver_tausch {r : Raw} (pr : Primitive r) (j : Fin 3) :
    let N := (fun i => rawValue r (ort i)) ∘ um j
    Nat.gcd (Nat.gcd (N 0) (N 1)) (Nat.gcd (N 2) (N 3))=1 := by
  dsimp only
  let g := Nat.gcd (Nat.gcd (A r) r.a) (Nat.gcd (b r) r.c)
  have ga : g∣r.a := (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _)
  have gA : g∣A r := (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _)
  have gb : g∣b r := (Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_left _ _)
  have gc : g∣r.c := (Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_right _ _)
  have gt := (Nat.dvd_add_right ga).mp gA
  have one : g=1 := Nat.dvd_one.mp (pr ▸ Nat.dvd_gcd (Nat.dvd_gcd ga gb) (Nat.dvd_gcd gc gt))
  dsimp [g] at one
  fin_cases j
  · exact one
  · change Nat.gcd (Nat.gcd (A r) (b r)) (Nat.gcd r.a r.c)=1
    convert one using 1
    ac_rfl
  · change Nat.gcd (Nat.gcd (A r) r.c) (Nat.gcd r.a (b r))=1
    convert one using 1
    ac_rfl

private theorem echtes_minor {r : Raw} {p q : ℕ} (o : Ordered r) (e : EqualProduct r)
    (rk : RankTwo r p q) (six : Sechs r) (j : Fin 3) :
    zeile r p (um j 2)*zeile r q (um j 3)-zeile r q (um j 2)*zeile r p (um j 3)≠0 := by
  let P := zeile r p ∘ um j
  let Q := zeile r q ∘ um j
  let f := ort ∘ um j
  have ne : f 0≠f 1 := by
    intro same
    have ax := congrArg Endpoint.axis same
    have hi := congrArg Endpoint.high same
    have d : ∀ n : Fin 3, (ort (um n 0)).axis≠(ort (um n 1)).axis ∨
        (ort (um n 0)).high≠(ort (um n 1)).high := by decide +kernel
    exact (d j).elim (fun k => k ax) (fun k => k hi)
  apply minor_nichtnull
  intro u v k2 k3
  change u*P 2+v*Q 2=0 at k2
  change u*P 3+v*Q 3=0 at k3
  have relation (x y z h : ℚ) (K : InPlane r x y z h) :
      ((u*P 0+v*Q 0:ℤ):ℚ)*eval (f 0) x y z h + ((u*P 1+v*Q 1:ℤ):ℚ)*eval (f 1) x y z h=0 := by
    let V := fun i => eval (f i) x y z h
    have ep : (P 0:ℚ)*V 0+(P 1:ℚ)*V 1+(P 2:ℚ)*V 2+(P 3:ℚ)*V 3=0 := ebenenzeile K p j
    have eq : (Q 0:ℚ)*V 0+(Q 1:ℚ)*V 1+(Q 2:ℚ)*V 2+(Q 3:ℚ)*V 3=0 := ebenenzeile K q j
    have c2 : (u:ℚ)*P 2+v*Q 2=0 := by exact_mod_cast k2
    have c3 : (u:ℚ)*P 3+v*Q 3=0 := by exact_mod_cast k3
    change ((u*P 0+v*Q 0:ℤ):ℚ)*V 0 + ((u*P 1+v*Q 1:ℤ):ℚ)*V 1=0
    push_cast
    linear_combination u*ep+v*eq - V 2*c2 - V 3*c3
  obtain ⟨k0,k1⟩ := ZweiFormen.unabhaengig o e (fun s => ne (six _ _ s)) relation
  apply vier_spalten_frei rk j
  intro i
  fin_cases i
  · exact k0
  · exact k1
  · exact k2
  · exact k3

theorem paarteiler {r : Raw} {p q : ℕ} (o : Ordered r) (pr : Primitive r) (e : EqualProduct r)
    (rk : RankTwo r p q) (six : Sechs r) (j : Fin 3) :
    Nat.gcd (A r) (rawValue r (ort (um j 1))) ≤ 8*(Nat.log 2 (A r))^2 := by
  let N := (fun i => rawValue r (ort i)) ∘ um j
  let P := zeile r p ∘ um j
  let Q := zeile r q ∘ um j
  have first : N 0=A r := by fin_cases j <;> rfl
  have dv := SchrittGitter.teilt_minor (N:=N) (P:=P) (Q:=Q) (rohzeile o e p j) (rohzeile o e q j)
    (Nat.gcd_dvd_left (N 0) (N 1)) (Nat.gcd_dvd_right _ _) (primitiver_tausch pr j)
  have pos := Int.natAbs_pos.mpr (echtes_minor o e rk six j)
  have hh := (Nat.le_of_dvd pos dv).trans (betrag_minor o rk (um j 2) (um j 3))
  rw [first] at hh
  exact hh

#print axioms paarteiler
end SechsNetz.Minoren
