module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Bin.Reduce
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Bin.Residual
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Vacuum.Span
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Choose a single regularization scale for the requested error.
The same partition is visible to the signed operator and its adjoint. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Vacuum

open Filter
open Selection.Threshold (Fiber)
open Positive.Cross (Frame)
open Positive.Disk.Split (Mask Column Operator Refines actual)
open Positive.Disk.Cone (Acts)

variable {U : Ultrafilter ℕ} {d : ℕ → ℕ} {S : ∀ i, Mask (d i)} {hd : ∀ i, 1 ≤ d i}
    {u : ∀ i, Column (S i)} {Y : ∀ i, Operator (S i)}
    {P : Fiber} [CompleteSpace P.E] {F : Frame P (U : Filter ℕ)} {A : P.E →L[ℝ] P.E}

theorem Spans.refines (hs : Spans F hd u) (hw : Projection.Witness F hd u)
    (ha : Acts F (fun i => actual (hd i) (Y i)) A) : Refines F hd u Y := by
  intro ε hε
  obtain ⟨m,b,v,L,hL,hb,he⟩ := hs (ε/4) (by positivity)
  let r := (ε/2) / (L+1)
  have hr : 0 < r := by unfold r; positivity
  have hδ := pow_pos hr 2
  have hred := Cut.regularize (Cut.reduces hw.carries hb) hδ
  obtain ⟨x,_,hx⟩ := hw.reference
  refine ⟨m,fun i => Cut.cells (u i) (b i) hδ,hred.visible ⟨x,hx⟩ ha,
    .of_forall fun i => Cut.cells_nonnegative _ _ hδ (hw.nonnegative i),?_⟩
  filter_upwards [he] with i hi
  refine (Cut.residual (u i) (b i) (hd i) hδ (v := fun k => v k i) hi.1 hi.2).trans ?_
  rw [Real.sqrt_sq hr.le]
  have h : r * (L+1) = ε/2 := div_mul_cancel₀ _ (by positivity)
  linarith only [h,hr]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Vacuum
end
