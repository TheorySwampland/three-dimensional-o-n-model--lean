module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Angular.Ratio.Common
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Chess.Insert

/-! # A single cell reads the same insertion in all containing periods -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Angular

open UniqueCFT.Entropy
open Equator.Plane (Bit place)
open Equator.Plane.Bridge (Row)
open Recovery.Plane.Sheet.Mirror.Assembly (kernel)
open Chess (Box Local firstCell State represents period cell cell_cast)

variable {s : Finset Bit}

/-- A coordinate in the cell, extended by truncation outside its range. -/
def cellIndex (k : ℕ) (x : ℤ) : Fin (k + 1) :=
  ⟨min x.toNat k, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩

theorem cellIndex_val {k : ℕ} {x : ℤ} (hx : x ≤ k) :
    (cellIndex k x).val = x.toNat := min_eq_left (by omega)

private theorem cell_index_cast (m k : ℕ) [NeZero m] {x : ℤ} (hx : 0 ≤ x) (hk : x ≤ k) :
    cell m (k + 1) (0, cellIndex k x) = (x : ZMod (m * (k + 1))) := by
  rw [cell_cast, ZMod.val_zero, mul_zero, zero_add, cellIndex_val hk, ← Int.cast_natCast,
    Int.toNat_of_nonneg hx]

theorem sectionAt_cell_coords (m k l : ℕ) [NeZero m] (a z : Sweep.Site)
    (hz : 0 ≤ z 0 + a 0 ∧ z 0 + a 0 ≤ k ∧ 0 ≤ z 1 + a 1 ∧ z 1 + a 1 ≤ l) :
    (cell m (k + 1) (0, cellIndex k (z 0 + a 0)), cell m (l + 1) (0, cellIndex l (z 1 + a 1))) =
      sectionAt (sectionAt (0 : Flat.Section (period m k) (period m l)) a) z := by
  rw [cell_index_cast m k hz.1 hz.2.1, cell_index_cast m l hz.2.2.1 hz.2.2.2]
  change ((↑(z 0 + a 0) : ZMod (m * (k + 1))), (↑(z 1 + a 1) : ZMod (m * (l + 1)))) =
    ((↑(z 0) + (↑(a 0) + 0) : ZMod (m * (k + 1))),
      (↑(z 1) + (↑(a 1) + 0) : ZMod (m * (l + 1))))
  simp [Int.cast_add]

theorem sectionAt_cell_inj (m k l : ℕ) [NeZero m] (a : Sweep.Site)
    (h : ∀ z ∈ edgeNeighbourhood (s.image Prod.fst),
      0 ≤ z 0 + a 0 ∧ z 0 + a 0 ≤ k ∧ 0 ≤ z 1 + a 1 ∧ z 1 + a 1 ≤ l) :
    Set.InjOn (sectionAt (sectionAt (0 : Flat.Section (period m k) (period m l)) a))
      (↑(edgeNeighbourhood (s.image Prod.fst))) := by
  intro z hz w hw he
  have hz' := h z hz
  have hw' := h w hw
  rw [← sectionAt_cell_coords m k l a z hz', ← sectionAt_cell_coords m k l a w hw'] at he
  have h0 := congrArg (fun p : ZMod m × Fin (k + 1) => p.2.val)
    ((cell m (k + 1)).injective (congrArg Prod.fst he))
  have h1 := congrArg (fun p : ZMod m × Fin (l + 1) => p.2.val)
    ((cell m (l + 1)).injective (congrArg Prod.snd he))
  simp only [cellIndex_val hz'.2.1, cellIndex_val hw'.2.1] at h0
  simp only [cellIndex_val hz'.2.2.2, cellIndex_val hw'.2.2.2] at h1
  funext j
  fin_cases j
  · change z 0 = w 0
    omega
  · change z 1 = w 1
    omega

/-- Extend the two angular cell slices to a spin field using the indicated origin. -/
def cellField {k l n : ℕ} (a : Sweep.Site) (u v : Box (Bits n) k l) : SpinConfiguration 2 :=
  fun p => canonical n
    ((if p 0 = 0 then u else v) (cellIndex k (p 1 + a 0)) (cellIndex l (p 2 + a 1)))

theorem cellField_zero {k l n : ℕ} (a : Sweep.Site) (u v : Box (Bits n) k l) (z : Sweep.Site) :
    cellField a u v (place z) = canonical n (u (cellIndex k (z 0 + a 0)) (cellIndex l (z 1 + a 1))) := by
  simp [cellField, place]

theorem cellField_one {k l n : ℕ} (a : Sweep.Site) (u v : Box (Bits n) k l) (z : Sweep.Site) :
    cellField a u v (place z + Pi.single 0 1) =
      canonical n (v (cellIndex k (z 0 + a 0)) (cellIndex l (z 1 + a 1))) := by
  simp [cellField, place]

/-- The reading of a local matrix using the two layers of a chessboard cell. -/
def cellRead (k l n : ℕ) (a : Sweep.Site) (M : Matrix (Row s) (Row s) ℂ) : Local (Bits n) k l :=
  fun u v => kernel M (cellField a u v)

/-- As long as the incident neighborhood fits in the cell, this one
local reading represents the same insertion for every number of cells. -/
theorem cellRead_represents (m k l n : ℕ) [NeZero m] (a : Sweep.Site)
    (M : Matrix (Row s) (Row s) ℂ) (hfit : ∀ j ∈ s, j.2 < n)
    (h : ∀ z ∈ edgeNeighbourhood (s.image Prod.fst),
      0 ≤ z 0 + a 0 ∧ z 0 + a 0 ≤ k ∧ 0 ≤ z 1 + a 1 ∧ z 1 + a 1 ≤ l) :
    represents (matrixPeriod (sectionAt (sectionAt (0 : Flat.Section (period m k) (period m l)) a))
      hfit M) (cellRead k l n a M) := by
  intro u v
  let a' : Flat.Section (period m k) (period m l) := sectionAt 0 a
  rw [ratio_eq_kernel a' hfit (sectionAt_cell_inj m k l a h) M (canonicalLayers_zero a' u v)
    (canonicalLayers_one a' u v)]
  unfold cellRead
  apply kernel_local M
  · intro z hz
    rw [canonicalLayers_zero, cellField_zero]
    exact congrArg (fun p : Flat.Section (period m k) (period m l) => canonical n (u p))
      (sectionAt_cell_coords m k l a z (h z hz)).symm
  · intro z hz
    rw [canonicalLayers_one, cellField_one]
    exact congrArg (fun p : Flat.Section (period m k) (period m l) => canonical n (v p))
      (sectionAt_cell_coords m k l a z (h z (subset_edgeNeighbourhood _ hz))).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Angular
end
