module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Shift.Track.Compare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Shift.Track.Product
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Shift.Track.Linear

/-! Convert the analytic inverse into another signed state. Keeping the displaced origin limit permits further products at a common physical time. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Shift.Track

open Filter Finset Asymptotics Meet Network Selection.Path Selection.Path.Series
open Move PowerSeries WordJet
open Reconcile.Projection (capture coeff_jet capture_inverse jet_linear)
open scoped Classical Topology _root_.Ring Matrix
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 1024
set_option maxRecDepth 5400

variable {κ X : Type} [Fintype κ] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {l : Filter ℕ} {w : ℕ → ℝ} {v : Family ℕ X X}

local notation "Op" => (κ → ℝ) →L[ℝ] κ → ℝ
variable {P Q : Family ℕ X ((κ → ℝ) →L[ℝ] κ → ℝ)}
    {D H : ℤ → Family ℕ X ((κ → ℝ) →L[ℝ] κ → ℝ)} {o : (κ → ℝ) →L[ℝ] κ → ℝ}
    {a : FormalMultilinearSeries ℝ ((κ → ℝ) →L[ℝ] κ → ℝ) ((κ → ℝ) →L[ℝ] κ → ℝ)}

theorem State.inverse (h : State l w v D P o) (hw : PositiveScale l w)
    (hu : IsUnit o) (ha : HasFPowerSeriesAt _root_.Ring.inverse a o) :
    State l w v (fun j => atTable a o (D j)) (atTable a o P) (o⁻¹ʳ) ∧
    ∀ᶠ s in l, ∀ j x,
      matrix (D j) s x * matrix (atTable a o (D j)) s x = 1 ∧
      matrix (atTable a o (D j)) s x * matrix (D j) s x = 1 := by
  obtain ⟨hp,hi⟩ := compare hw h hu ha
  have hb := Evaluates.field ha h.bounded h.base hw.zero
  refine ⟨⟨hp,?_,?_,hb.limit h.base hw.zero ha.analyticAt.continuousAt,hb.bounded⟩,hi⟩
  · intro s
    obtain ⟨m,hm⟩ := h.tail s
    exact ⟨m,fun j hj => congrArg (substitute a o) (hm j hj)⟩
  refine (ha.analyticAt.continuousAt.tendsto.comp h.limit).congr' ?_
  obtain ⟨_,hr⟩ := ha
  obtain ⟨C,hC⟩ := ((moving_expansion hr h.limit).2 (fun _ => 0) tendsto_const_nhds 0).bound
  filter_upwards [hC] with z hz
  rw [Function.comp_apply,atTable,substitute,origin_comp]
  simp only [zero_add,add_zero,jet_at_zero,norm_zero,pow_one,mul_zero] at hz
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hz (norm_nonneg _)))

theorem State.chain (h : State l w v D P o) {z : Op} (h' : State l w v H Q z) :
    State l w v (fun j => D j ⋄ H j) (P ⋄ Q) (o.comp z) :=
  h.product (ContinuousLinearMap.compL ℝ (κ → ℝ) (κ → ℝ) (κ → ℝ)) h'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Shift.Track
end
