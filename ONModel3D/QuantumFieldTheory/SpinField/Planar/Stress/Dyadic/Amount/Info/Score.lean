module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Info.Field

/-!
# The local score input to a conditional block field
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Probe

open MeasureTheory Critical NonGaussian Filter
open Gap.Report (Test)

structure Score {Ω : Type} [MeasurableSpace Ω] (B : Blocks Ω) (V₀ : Finset Site)
    (law : Finset Site → Ω → ProbabilityMeasure Ω) where
  score : Site → Ω → ℝ
  managed : ∀ v, Test (score v) 1
  positive : ∀ v x, 0 ≤ score v x
  known : ∀ v x y, (∀ u, ‖u-v‖ ≤ 4 → B.agree u x y) → score v x = score v y
  probe : ∀ {v V x y}, v ∈ V₀ → v ∈ V →
    (∀ u ∉ V, ‖u-v‖ ≤ 3 → B.agree u x y) →
    ∀ {g : Ω → ℝ} {D}, Test g D → (∀ z w, B.agree v z w → g z = g w) →
      (∫ z, g z ∂(law V x).toMeasure) - (∫ w, g w ∂(law V y).toMeasure) ≤
        D * (2 * ((∫ z, score v z ∂(law V x).toMeasure) +
          ∫ w, score v w ∂(law V y).toMeasure))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Probe
end
