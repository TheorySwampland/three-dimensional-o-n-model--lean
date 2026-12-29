module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Surface.Exterior

/-! Real-time commutation of rectangular readings with their joint exterior. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Surface

open Set Filter MeasureTheory StatisticalMechanics
open UniqueCFT.Entropy
open Light (Index Patch)
open Light.Plane (time observe rectangle samplePoint)
open NonGaussian (betaChi)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
  {t : ℕ → ℝ} {U : Ultrafilter ℕ} {V : Ultrafilter Index}
  (hν : IsFreeBoundaryState betaChi ν)
  (hV : (V : Filter Index) ≤ Light.mesh U) (ht : Tendsto t U atTop)

/-- The time interval for commuting with exterior readings depends only on the
rectangle and its separation from the exterior. -/
def TimedExterior : Prop :=
  ∀ a b : ℂ, ∀ δ : ℝ, 0 < δ → ∃ c : ℝ, 0 < c ∧
    ∀ u : ℝ, |u| < c → ∀ {Q P : Patch},
      (∀ᶠ p : Index in V, ∀ x ∈ Q p.1 p.2.1, samplePoint t p.1 x ∈ rectangle a b) →
      (∀ᶠ p : Index in V, ∀ y ∈ P p.1 p.2.1, ∀ z ∈ rectangle a b,
        δ ≤ dist (samplePoint t p.1 y) z) →
      ∀ X Y, Light.Wave.On V Q X → Light.Wave.On V P Y →
        Commute (time hν hV ht (u : ℂ) * observe hν hV ht X * time hν hV ht (-(u : ℂ)))
          (observe hν hV ht Y)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Surface
end
