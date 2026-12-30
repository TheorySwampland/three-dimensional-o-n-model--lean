module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Flux.Regular
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! A scalar derivative from displacement estimates with a cubic defect.
The width of the cutoff is proportional to the absolute displacement. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction.Flux

open QFTInfra.Foundation QFTInfra.CFT Critical NonGaussian MeasureTheory Filter Metric
open Equator.Rigid (normalizedKernel)
open Planar.Stress (Tensor magneticExtension)
open Planar.Stress.Insertion.Radial (Space Primary Eigen Good Word vector vector_eq_state)
open Planar.Stress.Insertion.Radial.Mirror (evaluate evaluate_smooth active values active_entry)
open Planar.Stress.WardFlux (jac)
open Planar.Stress.WardFlux.Single (Killing)
open Planar.Stress.Visible.Spin (Family)
open Uniqueness.Rank.Radial.Wall.Read (space)
open Thermal.Infrared.Energy (cut)
open Mobius Mobius.Table
open Selection.Letter.Packet.Field.Radial
open scoped Topology ContDiff RealInnerProductSpace

theorem interval_limit {g : ℝ → ℝ} (h : ∀ᶠ t in 𝓝 0, ContinuousAt g t) :
    Tendsto (fun t => ∫ r in Set.Icc (0:ℝ) 1, g (r*t)) (𝓝[≠] 0) (𝓝 (g 0)) := by
  obtain ⟨D,hD,ho,h₀⟩ := _root_.mem_nhds_iff.mp h
  let m (p : ℝ × ℝ) := p.2*p.1
  have hm : Continuous m := continuous_snd.mul continuous_fst
  have hc : ContinuousAt (fun t => ∫ r in Set.Icc (0:ℝ) 1, g (r*t)) 0 := by
    refine integral_continuous (f := g ∘ m) isCompact_Icc (ho.preimage hm)
      (fun r _ => show r*0 ∈ D by simpa using h₀) ?_
    intro p hp
    exact (show ContinuousAt g (m p) from hD hp).comp hm.continuousAt
  simpa only [mul_zero,setIntegral_const,Real.volume_real_Icc,sub_zero,zero_le_one,max_eq_left,one_smul]
    using hc.tendsto.mono_left (nhdsWithin_le_nhds (s := {(0:ℝ)}ᶜ))

theorem deriv_of_average {f g : ℝ → ℝ} (hg : ∀ᶠ t in 𝓝 0, ContinuousAt g t) {C : ℝ}
    (h : ∀ᶠ t in 𝓝[≠] (0:ℝ), |f t - f 0 - t * ∫ r in Set.Icc (0:ℝ) 1, g (r*t)| ≤ C * |t|^3) :
    HasDerivAt f (g 0) 0 := by
  let a (t : ℝ) := ∫ r in Set.Icc (0:ℝ) 1, g (r*t)
  have hp : Tendsto (fun t : ℝ => C * |t|^2) (𝓝[≠] 0) (𝓝 0) := by
    simpa using ((show Continuous fun t : ℝ => C * |t|^2 from by fun_prop).tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := {(0:ℝ)}ᶜ))
  have hl : Tendsto (fun t : ℝ => t⁻¹ * (f t - f 0) - a t) (𝓝[≠] 0) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hp
    filter_upwards [h,self_mem_nhdsWithin] with t ht ht'
    have ht₀ : t ≠ 0 := ht'
    have he : t⁻¹ * (f t - f 0) - a t = t⁻¹ * (f t - f 0 - t*a t) := by
      rw [mul_sub _ (f t - f 0) (t*a t),inv_mul_cancel_left₀ ht₀]
    rw [he,Real.norm_eq_abs,abs_mul,abs_inv,inv_mul_le_iff₀ (abs_pos.mpr ht₀)]
    exact ht.trans_eq (by ring)
  rw [hasDerivAt_iff_tendsto_slope_zero]
  simpa only [a,sub_add_cancel,zero_add,smul_eq_mul] using hl.add (interval_limit hg)

theorem deriv_of_frame {f g : ℝ → ℝ} (hg : ∀ᶠ t in 𝓝 0, ContinuousAt g t) {C : ℝ}
    (h : ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ u : ℝ, |u| ≤ reach →
      |f (d*u) - f 0 - (d*u) * ∫ r in Set.Icc (0:ℝ) 1, g (r*(d*u))| ≤ C*d^3) :
    HasDerivAt f (g 0) 0 := by
  have hp := reach_pos
  have ht : Tendsto (fun t : ℝ => |t|/reach) (𝓝[≠] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa using ((show Continuous fun t : ℝ => |t|/reach from by fun_prop).tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := {(0:ℝ)}ᶜ))
    · filter_upwards [self_mem_nhdsWithin] with t ht using div_pos (abs_pos.mpr ht) hp
  refine deriv_of_average hg (C := C/reach^3) ?_
  filter_upwards [ht.eventually h,ht.eventually self_mem_nhdsWithin] with t h₁ h₂
  let d := |t|/reach
  have hd : 0 < d := h₂
  have hu : |t/d| ≤ reach := by
    rw [abs_div,abs_of_pos hd,div_le_iff₀ hd,mul_comm,show d = |t|/reach from rfl,div_mul_cancel₀ _ hp.ne']
  have h₃ := h₁ (t/d) hu
  change |f (d*(t/d)) - f 0 - (d*(t/d)) * ∫ r in Set.Icc (0:ℝ) 1, g (r*(d*(t/d)))| ≤ C*d^3 at h₃
  rw [mul_div_cancel₀ t hd.ne'] at h₃
  refine h₃.trans_eq ?_
  unfold d
  rw [div_pow]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction.Flux
end
