module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Reference.Room
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Local.District
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Layout.Placement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The entire terminal report and both shifted reference tests fit the same enlarged cube. The comparison uses the true measured ruler at the selected mark. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Merge

open Critical Finset Filter Reference
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Relay.Layout (domain size Placed)
open Survey (Index shell thickness extentBox)
open Real (exp)
open scoped Classical Topology

variable {A : Type} [Fintype A] {m N P j c g d l R : ℕ} {K : Channel (width m) A}
    {p : List Signal.Mark} {i : Index p} {z v : Site}
    {δ σ a e C D : ℝ}

set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

variable (h : Expense.Record K g j p)
include h

theorem capacity (hc : 1 ≤ c) :
    extentBox m j + 4 * (width m * width m^j) ≤ size m (c*j) := by
  have ht := h.large
  have hb := h.base
  have hle : j ≤ c*j := Nat.le_mul_of_pos_left _ hc
  rw [extentBox,size,← Nat.mul_assoc 4,← Nat.add_mul]
  exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (width_pos m) hle)

theorem covered (hc : 1 ≤ c) :
    Survey.sites K (shell m g (thickness 4 j)) p ⊆ domain m (c*j) :=
  h.parcel.inside.trans (Critical.Cut.box_subset
    ((Nat.le_add_right ..).trans (capacity h hc)))

theorem smaller (i : Index p) : j^2 < (p.get i).2.1 := by
  apply Nat.cast_lt (α := ℝ) |>.mp
  exact lt_of_le_of_lt (le_mul_of_one_le_left (Nat.cast_nonneg _)
    (Nat.one_le_cast.mpr h.positive)) (small_charge h i)

theorem room (hc : 1 ≤ c) (i : Index p) (hv : ‖v‖ ≤ (p.get i).2.1) :
    Axial.Room (size m (c*j)) j (p.get i).1 (p.get i).2.1 v := by
  have hz : ‖(p.get i).1‖ ≤ (extentBox m j:ℝ) :=
    mem_box_norm.mp (h.parcel.inside (Survey.included K _ p i (by simp [Survey.support])))
  have ha := Nat.cast_le (α := ℝ) |>.mpr (capacity h hc)
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at ha
  unfold Axial.Room
  linarith only [hz,hv,ha,Nat.cast_le (α := ℝ) |>.mpr (h.upper i),
    Nat.cast_le (α := ℝ) |>.mpr (smaller h i).le]

theorem inside (hc : 1 ≤ c) (hN : 1 ≤ N) (i : Index p)
    (ht : width m * (32*thickness 4 ((c*j)^N)) ≤ R) (hr : R ≤ (p.get i).2.1) :
    Placed m N (c*j) R (p.get i).1 := by
  have hl := room h hc i (v := 0) (by rw [norm_zero]; exact Nat.cast_nonneg _)
  unfold Axial.Room at hl
  refine ⟨hN,h.large.trans (Nat.le_mul_of_pos_left _ hc),⟨h.base,ht⟩,?_⟩
  linarith only [hl,Nat.cast_le (α := ℝ) |>.mpr hr,norm_nonneg (0:Site),
    Nat.cast_nonneg (α := ℝ) (p.get i).2.1,Nat.cast_nonneg (α := ℝ) (j^2)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Merge
end
