module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Estimate

/-! Tests of the revealed angles and Gaussian coordinates can first
be integrated against the hidden spins. The two joint laws in this
identity use the same graph. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Relative

open MeasureTheory StatisticalMechanics
open StatisticalMechanics.LayerBridge.Capacity
open NonGaussian.Bridge (freeGraph)
open NonGaussian.Bridge.Prediction (observedSites)
open NonGaussian (betaChi)
open NonGaussian.Threshold (betaChi_pos)
open Channel (Data)

variable {I E K : Type} [Fintype I] [Fintype E] [Fintype K] [DecidableEq I]

private theorem fiber (A : Channel I K) (g : NonGaussian.Bridge.Graph I E) (S : Finset I)
    {u : Data I K → ℝ} (hu : UsesPins S u) (y : K → ℝ)
    (hc : Continuous fun ξ => u (ξ,y)) {F : (I → Spin 2) → ℝ} (hf : Continuous F) :
    (∫ ξ, u (ξ,y) * A.value g S F (ξ,y) * A.evidence g S (ξ,y) ∂LeeYang.prior I 2) =
      ∫ ξ, (u (ξ,y) * F ξ) * A.full g y ξ ∂LeeYang.prior I 2 := by
  refine Eq.trans ?_ (A.forecast_integral g S y (hc.mul hf))
  refine integral_congr_ae (ae_of_all _ fun ξ => congrArg (· * _) ?_)
  change u (ξ,y) * A.forecast g S ξ y F =
    A.forecast g S ξ y (fun ζ => u (ζ,y) * F ζ)
  rw [Channel.forecast,Channel.forecast,← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun η =>
    congrArg (· * F (splice S η ξ)) (hu ξ η y))

private theorem all_value (A : Channel I K) (g : NonGaussian.Bridge.Graph I E)
    (F : (I → Spin 2) → ℝ) (p : Data I K) :
    A.value g Finset.univ F p = F p.1 := by
  have h (η : I → Spin 2) : splice Finset.univ η p.1 = p.1 := by
    funext i
    simp [splice]
  simp only [Channel.value,Channel.forecast,h,integral_const,probReal_univ,one_smul]

theorem replace_value (A : Channel I K) (g : NonGaussian.Bridge.Graph I E) (S : Finset I)
    {u : Data I K → ℝ} (hu : UsesPins S u) (hm : Measurable u)
    {M : ℝ} (hb : ∀ p, |u p| ≤ M) (hc : ∀ y, Continuous fun ξ => u (ξ,y))
    {F : (I → Spin 2) → ℝ} (hf : Continuous F) (h₁ : ∀ ξ, |F ξ| ≤ 1) :
    (∫ p, u p * F p.1 ∂(A.joint g Finset.univ).toMeasure) =
      ∫ p, u p * A.value g S F p ∂(A.joint g S).toMeasure := by
  have h (B : Finset I) (hs : UsesPins B u) :
      (∫ p, u p * A.value g B F p ∂(A.joint g B).toMeasure) =
        (∫ y, ∫ ξ, (u (ξ,y) * F ξ) * A.full g y ξ ∂LeeYang.prior I 2) /
        NonGaussian.Bridge.vacuum g 1 := by
    rw [A.average_reverse g B (F := fun p => u p * A.value g B F p)
      (hm.mul (A.forecast_cont g B hf).measurable) (M := M)]
    · exact congrArg (· / _) (integral_congr_ae (ae_of_all _ fun y => fiber A g B hs y (hc y) hf))
    intro p
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (A.forecast_bound g B _ _ h₁)).trans (hb p)
  have h' : UsesPins Finset.univ u := by
    intro ξ η y
    rw [show splice Finset.univ η ξ = ξ by funext i; simp [splice]]
  have h'' := (h _ h').trans (h _ hu).symm
  simpa only [all_value] using h''

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Relative
