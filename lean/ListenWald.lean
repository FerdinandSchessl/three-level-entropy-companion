import Std

/-! Exact integer-part sets for the two-group forest comparison.

The table is indexed by three times the source axis plus the target axis.
Indices 0, 1, 2 denote the outer, middle, and final edge respectively.
The original and universal bounds use the same integer algorithm. -/
namespace ListenWald

set_option maxHeartbeats 0
set_option maxRecDepth 20000

def H : Nat := 2 * 21677^9

structure Profil where
  h : Nat
  s : Nat
  wU : Nat
  wV : Nat
  deriving Repr, DecidableEq

def profilesUpTo (limit maxExponent : Nat) : List Profil := Id.run do
  let mut result := []
  for g in [3:maxExponent+1] do
    if g % 2 == 1 then
      for s in [1:5] do
        let saturated := g^s
        for m in [1:maxExponent/saturated+1] do
          let h := m*saturated
          if h.gcd s == 1 && g.gcd m == 1 then
            let upper := g^h
            let lower := upper*saturated
            if lower ≤ limit then
              result := ⟨h,s,upper,lower⟩ :: result
  return result

def profile : List Profil := profilesUpTo H 130

abbrev Achsenpaar := Nat × Nat × Nat × Nat

def muster : List Achsenpaar :=
  [(0,1,0,0),(0,1,1,1),(0,2,0,1),(0,2,1,0),(1,2,0,0),(1,2,1,1)]

def breite (axis : Nat) : Nat := if axis == 1 then 2 else 1

def kappa (u v iu : Nat) : Nat :=
  if u == 0 && v == 1 then (if iu == 0 then 2 else 1)
  else if u == 0 then (if iu == 0 then 2 else 4)
  else (if iu == 0 then 1 else 2)

theorem zweierfenster {W i : Nat} (hW : 0 < W) (h₁ : W < 3*2^i)
    (h₂ : 3*2^i < 5*W) : W.log2 - 1 ≤ i ∧ i ≤ W.log2+1 := by
  have ha := Nat.log2_self_le (Nat.ne_of_gt hW)
  have hb := Nat.lt_log2_self (n := W)
  constructor
  · apply Nat.le_of_not_gt
    intro hn
    have hc : i+2 ≤ W.log2 := by omega
    have hd := Nat.pow_le_pow_right (n:=2) (by decide) hc
    rw [Nat.pow_add] at hd
    change 2^i * 4 ≤ 2^W.log2 at hd
    omega
  · apply Nat.le_of_not_gt
    intro hn
    have hc : W.log2+2 ≤ i := by omega
    have hd := Nat.pow_le_pow_right (n:=2) (by decide) hc
    rw [Nat.pow_add] at hd hb
    change 2^W.log2*4 ≤ 2^i at hd
    change W < 2^W.log2*2 at hb
    omega

def rand (maxExponent W μ i s k h : Nat) : List (Nat × Nat) := Id.run do
  let b := W.log2
  let mut result := []
  for d in [b-1:b+2] do
    let power := 2^d
    if d ≤ maxExponent && ((i == 0 && W < power) || (i == 1 && power < W)) then
      let D := (power-W)+(W-power)
      if k*h*D < μ*W*s then
        result := (μ*W,D) :: result
  return result

def ganzteil (n d offset : Nat) : Option Nat :=
  if d*offset < n then some (n/d-offset) else none

structure Ausgang where
  listen : List (List Nat)
  einzeln : List (Achsenpaar × Nat × Nat × Nat × Nat)
  deriving Repr, DecidableEq

def eintragen (tab : List (List Nat)) (pos x : Nat) : List (List Nat) :=
  let values := tab.getD pos []
  if values.contains x then tab else tab.set pos (x::values)

def einsortieren (n : Nat) : List Nat → List Nat
  | [] => [n]
  | x :: xs => if n ≤ x then n :: x :: xs else x :: einsortieren n xs

def sortiere : List Nat → List Nat
  | [] => []
  | x :: xs => einsortieren x (sortiere xs)

def computeAt (rows : List Profil) (maxExponent : Nat) : Ausgang := Id.run do
  let mut tab : List (List Nat) := List.replicate 9 []
  let mut one := []
  for f in rows do
    let n := f.h+f.s
    for e in muster do
      let (u,v,iu,iv) := e
      let k := kappa u v iu
      let upper := rand maxExponent f.wU (breite u) iu f.s k n
      let lower := rand maxExponent f.wV (breite v) iv f.s k f.h
      let ou := iu*breite u
      let ov := iv*breite v
      for (a,b) in upper do
        if let some x := ganzteil (a*f.h) (b*n) ov then
          tab := eintragen tab (3*u+v) x
      for (a,b) in lower do
        if let some x := ganzteil (a*n) (b*f.h) ou then
          tab := eintragen tab (3*v+u) x
      for (a,b) in upper do
        for (c,d) in lower do
          if let some x := ganzteil a b ou then
            if let some y := ganzteil (c*n) (d*f.h) ou then
              one := (e,n,f.h,x,y)::one
  return ⟨tab.map sortiere, one⟩

def berechne : Ausgang := computeAt profile 130

def tabelle : List (List Nat) :=
  [[], [2,11,21,23,26,31,33,66], [68],
    [3,7,8,11,20,28,35,45,49,72,105,131,146], [], [5,8,25,46,49,55,59,65,70,136],
    [18,23,66], [16,24,36,64,73], []]

def einzelfaelle : List (Achsenpaar × Nat × Nat × Nat × Nat) :=
  [((0,1,1,1),11,9,4,8), ((1,2,0,0),6,5,6,24)]

theorem profilzahl : profile.length = 52 := by decide +kernel

theorem tabelle_erzeugt : berechne.listen = tabelle := by decide +kernel

theorem einzelne_erzeugt : berechne.einzeln = einzelfaelle := by decide +kernel

theorem listen_disjunkt :
    ∀ x ∈ tabelle[3]!, x ∉ tabelle[6]! := by decide +kernel

theorem listen_disjunkt_y :
    ∀ x ∈ tabelle[1]!, x ∉ tabelle[7]! := by decide +kernel

theorem listen_disjunkt_z :
    ∀ x ∈ tabelle[2]!, x ∉ tabelle[5]! := by decide +kernel

theorem endurkunde :
    (∀ x ∈ berechne.listen[3]!, x ∉ berechne.listen[6]!) ∧
    (∀ x ∈ berechne.listen[1]!, x ∉ berechne.listen[7]!) ∧
    (∀ x ∈ berechne.listen[2]!, x ∉ berechne.listen[5]!) ∧
    (∀ e ∈ berechne.einzeln, e.2.2.2.1 ≠ e.2.2.2.2) := by
  rw [tabelle_erzeugt, einzelne_erzeugt]
  exact ⟨listen_disjunkt, listen_disjunkt_y, listen_disjunkt_z, by decide +kernel⟩

#print axioms zweierfenster
#print axioms endurkunde
#print axioms profilzahl
#print axioms tabelle_erzeugt
#print axioms einzelne_erzeugt
#print axioms listen_disjunkt
#print axioms listen_disjunkt_y
#print axioms listen_disjunkt_z
end ListenWald
