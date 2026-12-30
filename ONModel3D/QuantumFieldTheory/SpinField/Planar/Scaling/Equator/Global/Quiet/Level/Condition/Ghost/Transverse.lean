module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Condition.Ghost.Miss
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Condition.Ghost.Turn
import ONModel3D.StatisticalMechanics.FixedCenter.Large.Plane.Rotor
import ONModel3D.StatisticalMechanics.LayerBridge.Capacity.Mean
import Mathlib.Tactic.Ring

/-! The difference between the ordinary and doubly charged responses
at the common spin equals twice the transverse correlation in the field.
It bounds every walk that misses a pin set containing the common spin. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open NonGaussian.Bridge NonGaussian.Bridge.Prediction
open NonGaussian.Threshold (betaChi_pos)
open Current.Twist (action transverse transverse_nonneg continuous_action)
open LayerBridge.Capacity (mean_sub mean_const_mul)
open XY (evaluation point)

variable {Λ : Finset Site} {o i j : ↥Λ} {h : ↥Λ → ℝ}

private theorem fourier_pattern {E : Type} [Fintype E] (g : NonGaussian.Bridge.Graph ↥Λ E)
    (p : XY.Charge ↥Λ) :
    XY.fourier g.charge g.coupling p =
      ∫ σ, XY.re (p (XY.points ↥Λ σ)) ∂(pattern g).toMeasure := by
  rw [integral_pattern,XY.fourier,XY.coefficient,vacuum,Graph.weaken_one]
  simp only [density_eq,Graph.weaken_one]
  rw [← (XY.points_preserving ↥Λ).integral_comp (XY.points ↥Λ).measurableEmbedding]

theorem ghost_transverse (ho : Isolated o h) (hh : 0 ≤ h) (hi : i ≠ o) (hj : j ≠ o) :
    let g := ghost betaChi_pos.le o hh
    response g 1 i j - pairResponse g 1 i j o = 2 * transverse Λ h i j := by
  intro g
  let A := fun σ : Pattern 2 Λ => XY.re (point (σ i) / point (σ j))
  let B := fun σ : Pattern 2 Λ => XY.re (point (σ i) * point (σ j))
  have hA : Continuous A := XY.continuous_re.comp
    ((XY.point.continuous.comp (continuous_apply i)).div'
      (XY.point.continuous.comp (continuous_apply j)))
  have hB : Continuous B := XY.continuous_re.comp
    ((XY.point.continuous.comp (continuous_apply i)).mul
      (XY.point.continuous.comp (continuous_apply j)))
  have ha : response g 1 i j = LeeYang.mean (action Λ h) A := by
    rw [response_one,fourier_pattern,← ghost_mean ho hh]
    refine integral_congr_ae (ae_of_all _ fun σ => ?_)
    change XY.re (point (σ i) / point (σ j)) = XY.re (point (relativeSpin o σ i) /
      point (relativeSpin o σ j))
    rw [relativeSpin_point o σ hi,relativeSpin_point o σ hj,div_div_div_cancel_right]
  have hb : pairResponse g 1 i j o = LeeYang.mean (action Λ h) B := by
    simp only [pairResponse_eq,Graph.weaken_one,Pi.one_apply,Real.sqrt_one,one_mul]
    rw [fourier_pattern,← ghost_mean ho hh]
    refine integral_congr_ae (ae_of_all _ fun σ => ?_)
    change XY.re (point (σ i) * point (σ j) / point (σ o)^2) =
      XY.re (point (relativeSpin o σ i) * point (relativeSpin o σ j))
    rw [relativeSpin_point o σ hi,relativeSpin_point o σ hj,sq,mul_div_mul_comm]
  change _ = 2 * LeeYang.mean (action Λ h) (fun σ => (σ i).val 1 * (σ j).val 1)
  rw [ha,hb,← mean_sub _ hA hB (continuous_action h),← mean_const_mul]
  refine congrArg _ (funext fun σ => ?_)
  simp only [A,B,XY.real_div,XY.real_mul,FixedCenter.Large.Plane.im_point]
  ring

/-- The two roots may themselves be pinned. -/
theorem misses_transverse (ho : Isolated o h) (hh : 0 ≤ h) {S : Finset ↥Λ} (hs : o ∈ S)
    (i j : ↥Λ) : (misses (ghost betaChi_pos.le o hh) S i j).toReal ≤ 2 * transverse Λ h i j := by
  by_cases h₀ : i = o ∨ j = o
  · have he : i ∈ S ∨ j ∈ S := by
      rcases h₀ with rfl | rfl
      · exact .inl hs
      · exact .inr hs
    rw [misses,restrictedMass_zero _ _ _ he,ENNReal.zero_div,ENNReal.toReal_zero]
    exact mul_nonneg zero_le_two (transverse_nonneg h i j)
  exact (misses_le _ hs i j).trans_eq
    (ghost_transverse ho hh (not_or.mp h₀).1 (not_or.mp h₀).2)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition
end
