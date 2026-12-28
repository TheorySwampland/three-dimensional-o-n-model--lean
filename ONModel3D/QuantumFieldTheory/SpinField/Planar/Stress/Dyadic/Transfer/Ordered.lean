module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Table
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Dilate

/-! The two spacings in the marked insertion are generally unequal.
The ordered second derivatives use each mark's original window and
the velocity in units of the inserted mark. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Nets

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

open Chain.Variation

variable (N : Nets) (W : Grid.Window) (ν : Grid.Law) (r : ℕ)
    (ω : Sample) (k : Label) (S : Finset Label) (j : ↥S)

theorem surveyData :
    WindowData (N.survey W ν r ω k S j).pos (N.survey W ν r ω k S j).signal
      (N.survey W ν r ω k S j).velocity where
  signal _ := Signal.continuous_field _ _ _
  rate i a b := by
    change Continuous (fun σ => N.factor k i a •
      W.channel ν r N.k (N.length i.val.1) ω.1 (N.height ω i) (N.point ω i) (some a) b σ)
    have h : Continuous (W.channel ν r N.k (N.length i.val.1) ω.1 (N.height ω i)
        (N.point ω i) (some a) b) := Signal.continuous_field _ _ _
    exact h.const_smul (N.factor k i a)

def surveyAcceleration : Acceleration (N.surveyData W ν r ω k S j) where
  change i a b t :=
    Chain.Variation.sample ν r N.k (N.length i.val.1) (N.height ω i) (N.point ω i) t
      (scaledSecond W N.k ω.1 ((N.survey W ν r ω k S j).pos i)
        (N.length k.1 / N.length i.val.1) a b)
  commute i a b t := by
    rw [← map_sub, scaledSecond_bracket, map_sum, WindowData.drive]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [map_smul, mul_smul]
    rfl

def surveyOrdered (y : ↥S × Fin 2 → ℝ) :
    Chain.Ordered (Chain.Table.ofPosterior (N.survey W ν r ω k S j).pos ν
      (N.survey W ν r ω k S j).signal (N.survey W ν r ω k S j).velocity y) :=
  (N.surveyAcceleration W ν r ω k S j).ordered ν y

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Nets
end
