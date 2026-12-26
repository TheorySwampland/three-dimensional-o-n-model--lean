module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Spot.Product
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Push.Measure

/-! A change of the two complex coordinates in one row is dominated by the same constant as a change of the single pair. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Spot

open Finset MeasureTheory PhaseDiagram LeeYang
open Four.Stream
open Leaf (Side corner)
open scoped ENNReal ComplexConjugate

variable {N : ℕ+} {V E : Type} {m : ℕ} {Δ C R b s h δ y θ : ℝ}
variable (G : Graph N V E)

variable [DecidableEq V] [DecidableEq E]

omit [DecidableEq V] in
theorem row_eq (e : E) (f : (Bool → ℂ) → Bool → ℂ) :
    row e f = (MeasurableEquiv.curry E Bool ℂ).symm ∘
      single e f ∘ (MeasurableEquiv.curry E Bool ℂ) := rfl

omit [DecidableEq V] in
theorem measurable_row (e : E) {f : (Bool → ℂ) → Bool → ℂ} (hf : Measurable f) :
    Measurable (row e f) :=
  (MeasurableEquiv.curry E Bool ℂ).symm.measurable.comp
    ((measurable_single e hf).comp (MeasurableEquiv.curry E Bool ℂ).measurable)

theorem measurable_move (C δ θ : ℝ) (neg : Bool) (j : Site V E) :
    Measurable (move G C δ θ neg j) := by
  cases j with
  | inl v => exact (measurable_single v (Push.measurable_undo G.axes θ δ neg)).prodMap measurable_id
  | inr e => exact measurable_id.prodMap (measurable_row e (Disc.measurable_lift C δ θ neg))

theorem measurable_revise (m : ℕ) (C δ θ : ℝ) (neg : Bool) (j : Site V E) :
    Measurable (revise G (m := m) C δ θ neg j) :=
  (measurable_move G C δ θ neg j).prodMap measurable_id

theorem measurable_couple (m : ℕ) (C δ θ : ℝ) (neg : Bool) (j : Site V E) (I : Finset E) :
    Measurable (couple G (m := m) C δ θ neg j I) := by
  unfold couple
  split
  · exact measurable_id.prodMap (measurable_revise G m C δ θ neg j)
  · exact (measurable_revise G m C δ θ neg j).prodMap measurable_id

omit [DecidableEq V] in
theorem map_row [Fintype E] {β : ℝ} {f : (Bool → ℂ) → Bool → ℂ} {c : ℝ≥0∞} (e : E)
    (hf : Measurable f) (hc : c ≠ ⊤) (ha : (Fill.row β).map f ≤ c • Fill.row β) :
    (Measure.pi fun _ : Center E => Normal.gauss β 0).map (row e f) ≤
      c • (Measure.pi fun _ : Center E => Normal.gauss β 0) := by
  have hp := Convert.curry_preserving E Bool (Normal.gauss β 0)
  have h := Measure.map_mono (map_single e hf hc ha) (MeasurableEquiv.curry E Bool ℂ).symm.measurable
  unfold Fill.row at h
  rw [Measure.map_smul,(hp.symm _).map_eq] at h
  case hf => exact (MeasurableEquiv.curry E Bool ℂ).symm.measurable.aemeasurable
  rw [row_eq,← Measure.map_map (MeasurableEquiv.curry E Bool ℂ).symm.measurable
    ((measurable_single e hf).comp hp.measurable),
    ← Measure.map_map (measurable_single e hf) hp.measurable,hp.map_eq]
  exact h

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Spot
end
