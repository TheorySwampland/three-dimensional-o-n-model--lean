module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Label.Reading
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The relative entropy term has zero first variation along any orthogonal preparation tangent. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Label


open Filter MeasureTheory Set Real
open UniqueCFT.Entropy
open UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Entropy.PulseWord.Algebra.FiniteChain (score relative)
open UniqueCFT.Entropy.Kosaki (integrand)
open Corner.Linear (cost FiniteAt)
open Corner.Mix (Admissible Together reading label share twice copy pair pair_sq)
open Read.Mix (direction norm_direction)
open scoped Topology InnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {x y z w Ω : H} {p q a b s t : ℝ}

open Corner.Mix (reading_nonneg label_bound reading_smul)
open Corner.Approx (Rate)
variable [CompleteSpace H] {M : VonNeumannAlgebra H}

theorem residual {K : ℝ} (ht : 0 < t) :
    (2*(t^2*K)+2*binary t)/t ≤ 2*(t*K + ((1+t^2)*t-2*(log t*t))) := by
  rw [binary,log_pow,Nat.cast_ofNat,div_le_iff₀ ht]
  have h₁ := log_le_sub_one_of_pos (show 0 < 1+t^2 by positivity)
  linarith only [mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 1+t^2 by positivity)]

theorem vanishes (hm : Approximable M) (hΩ : ‖Ω‖ = 1)
    (hx : ‖x‖ = 1) (he : ⟪Ω,x⟫_ℂ = 0) (h : Corner.Approx.Rate M x Ω) :
    Tendsto (fun t : ℝ => Corner.Mix.reading M (Ω+(t:ℂ) • x) Ω / t) (𝓝[>] 0) (𝓝 0) := by
  let K := Corner.Mix.reading M x Ω
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hl : Tendsto (fun t : ℝ => log t*t) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Real.rpow_one] using tendsto_log_mul_rpow_nhdsGT_zero (show (0:ℝ)<1 by norm_num)
  have hu : Tendsto (fun t : ℝ => 2*(t*K + ((1+t^2)*t-2*(log t*t)))) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((ht.mul_const K).add ((((ht.pow 2).const_add 1).mul ht).sub
      (hl.const_mul 2))).const_mul 2
  have hp : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  refine squeeze_zero' (hp.mono fun t ht => div_nonneg (reading_nonneg _ _ hΩ) ht.le) ?_ hu
  filter_upwards [hp,ht.eventually_le_const zero_lt_one] with t ht ht'
  exact (div_le_div_of_nonneg_right (reading_le hm hΩ hx he h ⟨ht,ht'⟩) ht.le).trans (residual ht)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Label
end
