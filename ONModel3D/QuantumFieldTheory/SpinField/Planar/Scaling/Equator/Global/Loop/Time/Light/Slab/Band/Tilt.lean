module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Band.Isolate.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Plate.Four
import Mathlib.Tactic.FinCases

/-! # Four angular windows for each reflected band displacement -/

@[expose] public section
noncomputable section

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Band

open UniqueCFT.Entropy

/-- Four consecutive windows, with open space on both sides of the movable
window. The lifted angular coordinates have an interior margin. -/
def Tilted {n : ℕ} (M : Marks n) (L : ℕ) (a : Sweep.Site) (r : ℕ) (k : Fin 2)
    (selected : Mark → Bool) : Prop :=
  ∃ (f : Mark → Fin 4) (c : Fin 4 → ℤ),
    (∀ i, f i = 0 ↔ selected i = true) ∧
    c 0+L+2*r ≤ c 1 ∧ c 1+L ≤ c 2 ∧ c 2+L ≤ c 3 ∧
    c 3+L+2*r ≤ c 0+(markerPeriod L).val ∧
    ∀ i, ∃ v : ℤ, ∀ z ∈ (M.probe i.2).region, ∀ t : ℤ,
      |t-(if i.1.2.2 = 0 then 2*(L:ℤ)-1 else 6*(L:ℤ)-1)| ≤ 2*(r:ℤ) →
        let y := t+markerCoordinate L (axis k i) (z k+a k)-c (f i)+v*(markerPeriod L).val
        8*(r:ℤ) ≤ y ∧ y ≤ (L:ℤ)-8*r

private theorem bit (i : ZMod 2) : i = 0 ∨ i = 1 := (by decide : ∀ i : ZMod 2, i = 0 ∨ i = 1) i

private def mainIndex (flip : Bool) (s t : ZMod 2) (b : Bool) : Fin 4 :=
  if (s = 0 ↔ t = 0) then
    if b = decide (s = 0) then 0 else if flip then 3 else 1
  else
    if (b = decide (s = 0)) ↔ flip = false then (if flip then 1 else 2)
    else (if flip then 2 else 3)

private def mainStart (L R : ℕ) (flip : Bool) : Fin 4 → ℤ :=
  if flip then ![4*(L:ℤ)+R, 7*(L:ℤ)-R, 8*(L:ℤ)+R, 11*(L:ℤ)-R]
  else ![3*(L:ℤ)-R, 4*(L:ℤ)+R, 7*(L:ℤ)-R, 8*(L:ℤ)+R]

private def mainLift (flip : Bool) (s t : ZMod 2) (b : Bool) : ℤ :=
  if (s = 0 ↔ t = 0) then
    (if s = 0 then 0 else -1) + (if flip ∧ b ≠ decide (s = 0) then 1 else 0)
  else 0

private theorem main_position {r R L : ℕ} (hr : 2 ≤ r) (hrR : 32*r ≤ R) (_hL : 64*R ≤ L)
    (flip : Bool) (s t : ZMod 2) (b : Bool) {x u : ℤ}
    (hx : 8*|x-2*(L:ℤ)| ≤ L)
    (hside : if b = flip then x ≤ 2*(L:ℤ)-4*R else 2*(L:ℤ)+4*R ≤ x)
    (hu : |u-(if t = 0 then 2*(L:ℤ)-1 else 6*(L:ℤ)-1)| ≤ 2*(r:ℤ)) :
    let y := u+markerCoordinate L s x-mainStart L R flip (mainIndex flip s t b)+
      mainLift flip s t b*(8*(L:ℤ))
    8*(r:ℤ) ≤ y ∧ y ≤ (L:ℤ)-8*r := by
  have hx₁ := (mul_le_mul_of_nonneg_left (le_abs_self (x-2*(L:ℤ))) (by decide : (0:ℤ) ≤ 8)).trans hx
  have hx₂ := (mul_le_mul_of_nonneg_left (neg_le_abs (x-2*(L:ℤ))) (by decide : (0:ℤ) ≤ 8)).trans hx
  have hu' := abs_le.mp hu
  rcases bit s with hs | hs <;> rcases bit t with ht | ht <;> subst s <;> subst t <;>
    cases flip <;> cases b <;>
    simp [mainStart, mainIndex, mainLift, markerCoordinate] at hside hu' ⊢ <;> omega

private theorem mainIndex_zero (flip : Bool) (s t : ZMod 2) (b : Bool) :
    mainIndex flip s t b = 0 ↔ ((s = 0 ↔ t = 0) ∧ b = decide (s = 0)) := by
  rcases bit s with hs | hs <;> rcases bit t with ht | ht <;> subst s <;> subst t <;>
    cases flip <;> cases b <;> decide

private def crossIndex (s t : ZMod 2) : Fin 4 :=
  if s = 0 then (if t = 0 then 1 else 3) else (if t = 0 then 2 else 0)

private def crossStart (L : ℕ) : Fin 4 → ℤ :=
  ![3*(L:ℤ)-(L:ℤ)/2, 5*(L:ℤ)-(L:ℤ)/2, 7*(L:ℤ)-(L:ℤ)/2, 9*(L:ℤ)-(L:ℤ)/2]

private def crossLift (s t : ZMod 2) : ℤ :=
  if s ≠ 0 ∧ t ≠ 0 then -1 else 0

private theorem cross_position {r R L : ℕ} (hr : 2 ≤ r) (hrR : 32*r ≤ R) (hL : 64*R ≤ L)
    (s t : ZMod 2) {x u : ℤ} (hx : 8*|x-(L:ℤ)| ≤ L)
    (hu : |u-(if t = 0 then 2*(L:ℤ)-1 else 6*(L:ℤ)-1)| ≤ 2*(r:ℤ)) :
    let y := u+markerCoordinate L s x-crossStart L (crossIndex s t)+crossLift s t*(8*(L:ℤ))
    8*(r:ℤ) ≤ y ∧ y ≤ (L:ℤ)-8*r := by
  have hx₁ := (mul_le_mul_of_nonneg_left (le_abs_self (x-(L:ℤ))) (by decide : (0:ℤ) ≤ 8)).trans hx
  have hx₂ := (mul_le_mul_of_nonneg_left (neg_le_abs (x-(L:ℤ))) (by decide : (0:ℤ) ≤ 8)).trans hx
  have hu' := abs_le.mp hu
  rcases bit s with hs | hs <;> rcases bit t with ht | ht <;> subst s <;> subst t <;>
    simp [crossIndex, crossStart, crossLift, markerCoordinate] at hu' ⊢ <;> omega

private theorem crossIndex_zero (s t : ZMod 2) : crossIndex s t = 0 ↔ s ≠ 0 ∧ t ≠ 0 := by
  rcases bit s with hs | hs <;> rcases bit t with ht | ht <;> subst s <;> subst t <;> decide

namespace Marks

variable {n L R r : ℕ} {M : Marks n} {a : Sweep.Site} {j : Fin 2}

private theorem near (hp : Facing j L R a M.X.s M.Y.s) (i : Mark) (z : Sweep.Site)
    (hz : z ∈ (M.probe i.2).region) (k : Fin 2) :
    8*|z k+a k-(if k = j then 2*(L:ℤ) else L)| ≤ L := by
  have hs : z ∈ Word.incidentSites M.X.s ∪ Word.incidentSites M.Y.s := by
    cases h : i.2 <;> rw [h] at hz
    · exact Finset.mem_union_left _ hz
    · exact Finset.mem_union_right _ hz
  rcases hp with h | h
  · exact h.near z hs k
  · exact h.near z (by rwa [Finset.union_comm]) k

private theorem main_tilt_of_side (hp : Facing j L R a M.X.s M.Y.s)
    (hr : 2 ≤ r) (hrR : 32*r ≤ R) (hL : 64*R ≤ L) (flip : Bool)
    (hside : ∀ (i : Mark) (z : Sweep.Site), z ∈ (M.probe i.2).region →
      if i.2 = flip then z j+a j ≤ 2*(L:ℤ)-4*R else 2*(L:ℤ)+4*R ≤ z j+a j) :
    Tilted M L a r j (main j) := by
  have hpos : 0 < L := by omega
  let f (i : Mark) := mainIndex flip (axis j i) i.1.2.2 i.2
  let c := mainStart L R flip
  refine ⟨f, c, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    rw [show f i = mainIndex flip (axis j i) i.1.2.2 i.2 from rfl, mainIndex_zero, main]
    simp only [decide_eq_true_eq]
  · cases flip <;> simp [c, mainStart] <;> omega
  · cases flip <;> simp [c, mainStart] <;> omega
  · cases flip <;> simp [c, mainStart] <;> omega
  · rw [markerPeriod_val hpos]
    cases flip <;> simp [c, mainStart] <;> omega
  · intro i
    refine ⟨mainLift flip (axis j i) i.1.2.2 i.2, fun z hz t ht => ?_⟩
    rw [markerPeriod_val hpos, Nat.cast_mul, Nat.cast_ofNat]
    have hx : 8*|z j+a j-2*(L:ℤ)| ≤ L := by simpa using near hp i z hz j
    exact main_position hr hrR hL flip (axis j i) i.1.2.2 i.2 hx (hside i z hz) ht

/-- The two longitudinal bands can be split into ordered angular windows,
with the selected marks alone in the movable window. -/
theorem main_tilt (hp : Facing j L R a M.X.s M.Y.s) (hr : 2 ≤ r) (hrR : 32*r ≤ R) (hL : 64*R ≤ L) :
    Tilted M L a r j (main j) := by
  rcases hp with hp | hp
  · refine main_tilt_of_side (.inl hp) hr hrR hL false ?_
    intro i z hz
    cases hb : i.2 <;> rw [hb] at hz
    · exact hp.left z hz
    · exact hp.right z hz
  · refine main_tilt_of_side (.inr hp) hr hrR hL true ?_
    intro i z hz
    cases hb : i.2 <;> rw [hb] at hz
    · exact hp.right z hz
    · exact hp.left z hz

/-- The perpendicular displacement uses four windows centered at odd
multiples of the cell length in the lifted angular coordinate. -/
theorem cross_tilt (hp : Facing j L R a M.X.s M.Y.s) (hr : 2 ≤ r) (hrR : 32*r ≤ R) (hL : 64*R ≤ L) :
    Tilted M L a r (Equiv.swap 0 1 j) (cross j) := by
  have hpos : 0 < L := by omega
  let k := Equiv.swap 0 1 j
  have hk : k ≠ j := by fin_cases j <;> decide
  let f (i : Mark) := crossIndex (axis k i) i.1.2.2
  let c := crossStart L
  refine ⟨f, c, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    rw [show f i = crossIndex (axis k i) i.1.2.2 from rfl, crossIndex_zero, cross]
    simp only [decide_eq_true_eq, k]
  · simp [c, crossStart]
    omega
  · simp [c, crossStart]
    omega
  · simp [c, crossStart]
    omega
  · rw [markerPeriod_val hpos]
    simp [c, crossStart]
    omega
  · intro i
    refine ⟨crossLift (axis k i) i.1.2.2, fun z hz t ht => ?_⟩
    rw [markerPeriod_val hpos, Nat.cast_mul, Nat.cast_ofNat]
    have hx : 8*|z k+a k-(L:ℤ)| ≤ L := by simpa only [ite_eq_right hk] using near hp i z hz k
    exact cross_position hr hrR hL (axis k i) i.1.2.2 hx ht

end Marks
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Band
end
