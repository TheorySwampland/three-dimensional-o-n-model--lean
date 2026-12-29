module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Decay.Collar
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Decay.Window

/-! Arbitrarily small covariance of contractions in two actual
separated patches on the same planar refinement. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Decay

open Filter Metric MeasureTheory
open NonGaussian (betaChi)
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {U : Ultrafilter ℕ}
    {V : Ultrafilter Light.Index} {t : ℕ → ℝ} {ω : ℕ → Circle × ℂ} {ε : ℝ}

theorem window_covariance (hν : IsFreeBoundaryState betaChi ν) (ht : Tendsto t U atTop)
    (hω : ∀ i, (ω i).2 ∈ cell) (hV : (V : Filter Light.Index) ≤ Light.mesh U)
    (hε : 0 < ε) :
    ∃ L : ℝ, 2 < L ∧
      let P := Contact.test t ω (ball (0:ℂ) 1)
      let Q := Contact.test t ω (ball (L:ℂ) 1)
      (∀ᶠ i : Light.Index in V, P i.1 i.2.1 ∪ Q i.1 i.2.1 ⊆ Plane.layer i.2.1) ∧
        (∀ᶠ i : Light.Index in V, P.remove Q i.1 i.2.1 = Q i.1 i.2.1) ∧
        Splitting.CovBound V P Q ε := by
  have hδ : 0 < (ε/4)^2/54 := by positivity
  obtain ⟨L,hL,h⟩ := collar_info hν ht hω hδ
  exact ⟨L,hL,window_of_record hV hL hε h⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Decay
end
