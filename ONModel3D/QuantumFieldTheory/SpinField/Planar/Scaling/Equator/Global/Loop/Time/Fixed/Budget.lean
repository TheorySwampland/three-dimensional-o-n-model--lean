module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Fixed.Budget.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Fixed.Budget.Integral
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Fixed.Budget.Reserve
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! One positive local budget for the fixed-aperture argument. Its smoothed
value is dominated by an affine function of the physical time derivative. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Fixed

open MeasureTheory Real Filter Set
open UniqueCFT.Selection UniqueCFT.Selection.Loop
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open scoped Topology

open StatisticalMechanics
open NonGaussian (betaChi)
open Plane (entropy)
open Solo (signal q)
variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {α p x : ℝ}

private theorem all_terms {a r d k b z : ℝ} (hk : 0 ≤ k)
    (ha : a ≤ b + 128*d) (hr : r ≤ k*(1+a)) (hz : z ≤ d+8*π*r) :
    1+a+r+z ≤
      (1+(1+8*π)*k)*(1+b) + ((1+(1+8*π)*k)*128+1)*d := by
  have h₁ := mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ 1+8*π)
  have h₂ := mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ 1+(1+8*π)*k)
  linarith only [hz,h₁,h₂]

theorem support_at (hν : IsFreeBoundaryState betaChi ν) (ha : 0 < α)
    (hp : 0 < p) (hx : exp x ≤ 1/16) {B K : ℝ} (hB : 0 ≤ B) (hK : 0 ≤ K)
    (h : ∀ t, smooth α (action (entropy ν) p x) t ≤ B + 128*smooth α (driver (entropy ν) p x) t)
    (hr : ∀ t, Weighted α (reserve (entropy ν) x) t ∧
      smooth α (reserve (entropy ν) x) t ≤ K*(1+smooth α (action (entropy ν) p x) t)) :
    Support α (driver (entropy ν) p x) (budget (entropy ν) p x) := by
  let G := driver (entropy ν) p x
  let W := fun u => |G u|
  have hg (t : ℝ) : Weighted α G t :=
    (driver_weighted hν ha hp hx).all ha (driver_measurable hν hp x) t
  have hw (t : ℝ) : Weighted α W t := by
    simpa only [Weighted,W,abs_mul,abs_of_nonneg (timeKernel_nonneg ha _)] using (hg t).abs
  have hh := action_weighted hν ha hp hx
  refine ⟨budget_measurable hν hp x,fun t => zero_le_one.trans (budget_one hν hp hx t),
    fun t => (((weighted_const ha 1 t).add (hh t)).add (hr t).1).add (hw t),
    (1+(1+8*π)*K)*(1+B), (1+(1+8*π)*K)*128+1,by positivity,by positivity,?_⟩

  intro t
  have hi := weighted_const ha 1 t
  have hm := (hr t).1
  have h₁ := Solo.smooth_mono ha (hw t) ((hg t).add (hm.scale (8*π)))
    (driver_abs hν hp hx)
  rw [Solo.smooth_sum (hg t) (hm.scale (8*π)),Solo.smooth_scale] at h₁
  have hc : smooth α (fun _ => 1) t = 1 := by
    simpa only [smooth,mul_one] using kernel_mass ha
  change smooth α (fun u => 1+action (entropy ν) p x u + reserve (entropy ν) x u + W u) t ≤ _
  rw [Solo.smooth_sum ((hi.add (hh t)).add hm) (hw t),Solo.smooth_sum (hi.add (hh t)) hm,
    Solo.smooth_sum hi (hh t),hc]
  exact all_terms hK (h t) (hr t).2 h₁

theorem support_small (hν : IsFreeBoundaryState betaChi ν) (ha : 0 < α) (hu : α < 1/64) :
    ∃ p₀ : ℝ, 0 < p₀ ∧ p₀ ≤ 1/384 ∧ ∀ p ∈ Ioc (0:ℝ) p₀, ∀ᶠ x in atBot,
      Support α (driver (entropy ν) p x) (budget (entropy ν) p x) := by
  obtain ⟨p₀,hp₀,hp₀',h⟩ := action_cost hν ha hu
  refine ⟨p₀,hp₀,hp₀',?_⟩
  intro p hp
  have hp' : p ∈ Ioc (0:ℝ) (1/12) := ⟨hp.1,by linarith only [hp.2,hp₀']⟩
  filter_upwards [h p hp,reserve_bound hν ha hu hp',
    tendsto_exp_atBot.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/16))]
    with x h₁ h₂ hx
  obtain ⟨B,hB,hb⟩ := h₁
  obtain ⟨K,hK,hk⟩ := h₂
  exact support_at hν ha hp.1 hx.le hB hK hb hk

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Fixed
end
