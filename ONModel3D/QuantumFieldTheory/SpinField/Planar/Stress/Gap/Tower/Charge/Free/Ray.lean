module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Free.Laurent

/-! # Expansion along a rescaled magnetic ray -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Charge.Chart

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction Construction.ContactGrid
open Construction.Response (mesh mesh_val mesh_vanishing)
open scoped Topology ContDiff

open Tier (Space basis turn basis_unit basis_inner)
open Tier.Ward (Velocity quadratic)
open Gap.Free.Motion (fromChart weights pull original translated response)
open Gap.Free (moved)
open scoped InnerProductSpace

namespace Ray

open Gap.Free.Multipole (Poly Growth)

def dilation (t : ℝ) := 2 / (2-t)

theorem dilation_zero : dilation 0 = 1 := by norm_num [dilation]

theorem dilation_pos {t : ℝ} (ht : t < 2) : 0 < dilation t :=
  div_pos zero_lt_two (sub_pos.mpr ht)

theorem analytic : AnalyticAt ℝ dilation 0 :=
  analyticAt_const.div (analyticAt_const.sub analyticAt_id) (by norm_num)

theorem analytic_weight (Δ : ℝ) : AnalyticAt ℝ (fun t => (dilation t ^ Δ)^2) 0 := by
  have hp : 0 < dilation 0 := dilation_pos zero_lt_two
  have h : AnalyticAt ℝ (fun t => Real.exp (Real.log (dilation t) * Δ)) 0 :=
    ((analytic.log hp).mul analyticAt_const).rexp'
  refine AnalyticAt.pow (h.congr ?_) 2
  filter_upwards [Iio_mem_nhds (show (0:ℝ)<2 by norm_num)] with t ht
  exact (Real.rpow_def_of_pos (dilation_pos ht) Δ).symm

theorem analytic_coeff (Δ a b c : ℝ) :
    AnalyticAt ℝ (fun t => (dilation t ^ Δ)^2 * Poly a b c (t*dilation t) / dilation t^3) 0 := by
  have h : AnalyticAt ℝ (fun t => t * dilation t) 0 := analyticAt_id.mul analytic
  refine ((analytic_weight Δ).mul ?_).div (analytic.pow _) (by simp [dilation_zero])
  exact ((analyticAt_const.mul (h.pow 2)).add (analyticAt_const.mul h)).add analyticAt_const

theorem expand {f : Space → ℝ} {g : ℝ → ℝ} {R B Δ : ℝ} {y : Space}
    (hf : Growth f R B) (hy : ‖y‖ = 1)
    (he : ∀ᶠ t in 𝓝[>] (0:ℝ), g t = (dilation t ^ Δ)^2 * f ((t*dilation t) • y)) :
    ∃ a b c L : ℝ, ∀ᶠ t in 𝓝[>] (0:ℝ),
      |g t - (a/t^3 + b/t^2 + c/t)| ≤ L := by
  obtain ⟨a,b,c,hu⟩ := hf.expansion
  obtain ⟨C,hC,hb⟩ := hf.representation.regular
  have h₁ : Tendsto (fun t => t * dilation t) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa only [Pi.mul_apply,id_eq,zero_mul] using!
      (continuousAt_id.mul analytic.continuousAt).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have h₂ : Tendsto (fun t => (dilation t ^ Δ)^2) (𝓝[>] (0:ℝ)) (𝓝 1) := by
    simpa only [dilation_zero,Real.one_rpow,one_pow] using!
      (analytic_weight Δ).continuousAt.tendsto.mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi 0))
  refine laurent (analytic_coeff Δ a (b y) (c y)) (C := 2*C) ?_
  filter_upwards [he,Ioo_mem_nhdsGT zero_lt_two,h₁.eventually_lt_const (half_pos hf.pos),
    h₂.eventually_lt_const one_lt_two] with t ht htp hr hw
  have hp := mul_pos htp.1 (dilation_pos htp.2)
  have hn : ‖(t*dilation t) • y‖ = t*dilation t := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hp,hy,mul_one]
  have he' := hu y hy _ hp hr
  rw [ht,← he',mul_pow]
  have h₀ : 0 < t := htp.1
  have hs := dilation_pos htp.2
  have hs' (w x z : ℝ) :
      w*x - w*(t^3*dilation t^3*(x-z))/dilation t^3/t^3 = w*z := by
    field_simp
    ring
  rw [hs',abs_mul,abs_of_nonneg (sq_nonneg _)]
  exact mul_le_mul hw.le (hb _ (hp.trans_eq hn.symm) (hn.trans_lt hr)) (abs_nonneg _)
    zero_le_two

end Ray

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Charge.Chart
end
