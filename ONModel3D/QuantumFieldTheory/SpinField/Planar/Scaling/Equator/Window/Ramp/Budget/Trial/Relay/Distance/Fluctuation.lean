module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Distance.Dyadic

/-! Every active smoothing scale keeps the high moment of its spatial
average. The pointwise cap also applies below the first active scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Distance

open MeasureTheory StatisticalMechanics PhaseDiagram
open LayerBridge.Surface
open Angle
open NonGaussian (betaChi)
open NonGaussian.Threshold (betaChi_pos)

variable {ν μ : ProbabilityMeasure (SpinConfiguration 2)}
    {D C S : Finset Site} {β : ℝ} {σ τ : SpinConfiguration 2}
open Plan.Scale
open Smoothing (K mass w)

variable {b s n r d p : ℕ} {o : Site} {A M : ℝ}
open NonGaussian.Qualification (amplitude)

theorem power_of_le {Ω : Type} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω]
    [OpensMeasurableSpace Ω] {π : Measure Ω} [IsFiniteMeasure π] {f g : Ω → ℝ}
    (hg : Continuous g) (hf : ∀ z, 0 ≤ f z) (hm : 0 ≤ M) (hu : ∀ z, f z ≤ M * g z)
    (he : (∫ z, g z ^ p ∂π) ≤ A ^ p) :
    (∫ z, f z ^ p ∂π) ≤ (M * A) ^ p := by
  have hj : Integrable (fun z => g z ^ p) π :=
    (hg.pow p).integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [mul_pow]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he (pow_nonneg hm p))
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg (ae_of_all _ fun z => pow_nonneg (hf z) p)
    (hj.const_mul _) (ae_of_all _ fun z => ?_)
  exact (pow_le_pow_left₀ (hf z) (hu z) p).trans_eq (mul_pow _ _ _)

theorem fluctuation_upper (hν : IsFreeBoundaryState betaChi ν)
    (hb : 1 ≤ b) (hd : 128 * r ≤ d) (o : Site)
    (hs : 1 ≤ s) (hu : 64 * b * s ≤ d) (σ : SpinConfiguration 2) :
    fluctuation ν r d o b s σ ≤ 2 * pointFactor b := by
  rw [mul_assoc] at hu
  have hw := variation.block_upper hν (show b * s + r ≤ d by omega) o σ
  rw [mul_comm 2]
  exact (fluctuation_le hν r d o hb hs σ).trans
    (mul_le_mul_of_nonneg_left hw (pointFactor_pos b).le)

theorem chosen_bounds (b r : ℕ) (hs : 1 ≤ s) :
    1 ≤ chosen b r s ∧ chosen b r s ≤ s := by
  unfold chosen
  split <;> simp [hs]

theorem chosen_power (hν : IsFreeBoundaryState betaChi ν)
    (h : variation.Averaged ν (amplitude ν) p A) (hb : 1 ≤ b)
    (hr : 1 ≤ r) (o : Site) (hs : 1 ≤ s) (hu : 64 * b * s ≤ d) (hl : 2 * r ≤ b * s) :
    (∫ σ, fluctuation ν r d o b (chosen b r s) σ ^ p ∂(Collar.localLaw o d).toMeasure) ≤
      (pointFactor b * A * amplitude ν (b * s) / amplitude ν r) ^ p := by
  rw [mul_assoc] at hu
  rw [chosen, ite_eq_left hl, mul_assoc (pointFactor b), mul_div_assoc (pointFactor b)]
  exact power_of_le (variation.continuous_block ν r (move o (box d)) o (b * s))
    (fluctuation_nonneg _ _ _ _ _ _) (pointFactor_pos b).le
    (fluctuation_le hν r d o hb hs) (h hr hl (by omega) o)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Distance
end
