module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Trial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Overlap
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote.Standard

/-! Critical calibration before selecting a magnetic limit.
The same susceptibility and exponent work for all prices and pin sets. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open NonGaussian (betaChi boxSum)
open NonGaussian.Threshold (betaChi_pos)
open NonGaussian.Bridge (freeGraph)
open NonGaussian.Bridge.Prediction (observedSites)
open Stress.Fixed.Construction.Displacement.Report.Layer (rect)

variable {μ : ProbabilityMeasure (SpinConfiguration 2)}

theorem calibration_of_twist (hμ : IsFreeBoundaryState betaChi μ) (ht : Current.BoundedTwist) :
    ∃ D C ν, Calibration μ D C ν := by
  obtain ⟨η,hη,c,hc,B,_,hg⟩ := Thermal.Length.Remote.growth ht
  exact calibration hμ ht hη hc hg

/-- The exponent is independent of the rectangle count, the precision bound,
and the graph containing the box. The majorant can be chosen before
specifying any finite Gaussian table. -/
theorem Overlap.uniform_of_twist (hμ : IsFreeBoundaryState betaChi μ) (ht : Current.BoundedTwist) :
    ∃ γ : ℝ, 1 < γ ∧ ∀ M : ℝ, 0 < M → ∀ k : ℕ, ∃ F : ℝ, 0 < F ∧
      ∀ {B : ℕ}, 1 ≤ B → ∀ (y : Site) (Λ : Finset Site),
      move y (box (20*B)) ⊆ Λ → ∀ R : Finset (Site × Site), R.card ≤ k →
      ∃ K : Site → Site → ℝ, (∀ x z, 0 ≤ K x z) ∧
        (∑ x ∈ move y (box (7*B)), ∑ z ∈ move y (box (7*B)), K x z ^ γ) ≤
          F*(B:ℝ)^6 ∧
        ∀ {I : Type} [Fintype I] (A : Channel ↥Λ I), (∀ i, 0 ≤ A.amp i) →
          (∀ u, A.price u ≤ M / boxSum μ B) → ∀ i j (x z : ↥Λ),
          x.val ∈ move y (box (7*B)) → z.val ∈ move y (box (7*B)) →
          A.moment (freeGraph betaChi_pos.le Λ) (observedSites Λ (R.biUnion rect))
            i j x z 2 ≤ K x.val z.val * (boxSum μ B / (B:ℝ)^3)^2 := by
  obtain ⟨D,C,ν,a⟩ := calibration_of_twist hμ ht
  exact ⟨Overlap.exponent ν, Overlap.exponent_gt a.profile.lower a.profile.upper,
    fun _ hM k => Overlap.uniform_profile hμ a.one a.profile a.upper hM k⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge
