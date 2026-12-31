module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Actual
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Growth.Private.Volume
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Initial.Comparison

/-! Read the tested table directly on the tilted spin and private
record. Comparisons can remove some factors while retaining the
original partition function. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision

open MeasureTheory StatisticalMechanics
open scoped Classical
open Shield.Frontier (Bounded)
open Shield.Frontier.Letter (Comparison)

variable {B U : Type} [Fintype B] [Fintype U] {m : ℕ}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} (a : Growth.Private.Volume ν B U m)
    (i : ℕ) (S : Finset Site)

def view (x : Pattern 2 a.region × a.State) := S.restrict (a.observe i x.2)

theorem sample_eq (g : (↥S → B) → ℝ) :
    sample a.experiment i S g = ∫ x, g (view a i S x) ∂(a.tilt.weight a.base).law :=
  ((Shield.Raw.display a.weight).law (fun w => g (S.restrict (a.observe i w)))).symm

variable [MeasurableSpace B]
    {Ω : Type} [MeasurableSpace Ω] {τ : Measure Ω} {v : Ω → (↥S → B)} {χ : ℝ}

theorem measurable_view : Measurable (view a i S) :=
  (measurable_of_countable (fun w => S.restrict (a.observe i w))).comp measurable_snd

theorem sample_close (h : Comparison a.base a.tilt τ (view a i S) v χ) (hχ : 0 ≤ χ)
    (g : (↥S → B) → ℝ) (hg : Bounded g) :
    (∫ x, g (v x) ∂τ) ≤ sample a.experiment i S g + h.error := by
  rw [sample_eq]
  exact h.close hχ (measurable_view a i S) g hg

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision
end
