module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Free.Multipole.Split
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Free.Multipole.Source
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Representation by two Newton layers

The outer layer gives a bounded function on half the inner radius.
The inner layer gives a source with the orientation of the outward
normal reversed.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Free

open Filter Tier
open scoped Topology InnerProductSpace

namespace Multipole

open MeasureTheory Metric
open StatisticalMechanics.PhaseDiagram.Decay
open OrderedPhase.Newton (laplacian slope continuous_laplacian compact_laplacian)

variable {f : Space → ℝ} {R r s : ℝ} {x y : Space}

theorem Source.scale {u : ℝ → Space → ℝ} (h : Source u) (c : ℝ) :
    Source (fun r x => c * u r x) := by
  refine ⟨h.cont.mono (fun _ hc => continuous_const.mul hc),
    h.compact.mono (fun _ hc => hc.mul_left),?_,?_⟩
  · filter_upwards [h.outside] with r hr x hx
    rw [hr x hx,mul_zero]
  have ht := h.decay.const_mul |c|
  rw [mul_zero] at ht
  refine ht.congr' (Eventually.of_forall fun r => ?_)
  simp only [moment,abs_mul,mul_assoc,integral_const_mul]

theorem Punctured.bound_outer (h : Punctured f R) (hy : ‖y‖ < R/2) :
    |field (shell f R) y| ≤ (∫ x, |shell f R x|) * (R/2)⁻¹ := by
  have hi : Integrable (shell f R) :=
    (h.continuous h.pos le_rfl).integrable_of_hasCompactSupport (shell_compact _ h.pos)
  rw [field,← Real.norm_eq_abs,← integral_mul_const]
  refine norm_integral_le_of_norm_le (hi.abs.mul_const _) (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs,abs_mul,abs_inv,abs_of_nonneg (norm_nonneg _)]
  rcases lt_or_ge ‖x‖ R with hx|hx
  · rw [h.inner h.pos le_rfl hx,abs_zero,zero_mul,zero_mul]
  exact mul_le_mul_of_nonneg_left (inv_anti₀ (half_pos h.pos)
    (by linarith [norm_le_norm_sub_add x y])) (abs_nonneg _)

theorem Punctured.potential (h : Punctured f R) (hr : 0 < r)
    (hx : 3/2*r < ‖x‖) (hxR : ‖x‖ < R) :
    field (shell f R) x - field (shell f r) x = -(4 * Real.pi) * f x := by
  have hR : r ≤ R := by linarith
  have ho : ∀ᶠ y in 𝓝 x, shell f R y = 0 := by
    filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds hxR)] with y hy
    exact h.inner h.pos le_rfl hy
  have hi : ∀ᶠ y in 𝓝 x, shell f r y = 0 := by
    filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds hx)] with y hy
    exact shell_outer f hr hy
  have h₁ := integrable_kernel (h.continuous h.pos le_rfl) (shell_compact _ h.pos) ho
  have h₂ := integrable_kernel (h.continuous hr hR) (shell_compact _ hr) hi
  have he := Tensor.integral_laplacian_inv (h.window hr hR le_rfl) (window_compact _ hr hR) x
  rw [(window_middle (f := f) hr hx hxR).eq_of_nhds] at he
  rw [field,field,← integral_sub h₁ h₂,← he]
  exact integral_congr_ae (Eventually.of_forall fun _ => by simp only [h.split hr hR,sub_mul])

def edge (f : Space → ℝ) (R : ℝ) (x : Space) : ℝ :=
  -((4*Real.pi)⁻¹ * field (shell f R) x)

theorem Punctured.inner_limit (h : Punctured f R) (hx : 0 < ‖x‖) (hxR : ‖x‖ < R) :
    Tendsto (fun r => field (fun y => (4*Real.pi)⁻¹ * shell f r y) x)
      (𝓝[>] 0) (𝓝 (f x - edge f R x)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (half_pos hx)] with r hr
  have he := h.potential hr.1 (by linarith [hr.2] : 3/2*r < ‖x‖) hxR
  have hp := Real.pi_pos
  change f x - edge f R x = _
  rw [edge,sub_eq_add_neg,neg_neg]
  have hu : field (fun y => (4*Real.pi)⁻¹ * shell f r y) x = (4*Real.pi)⁻¹ * field (shell f r) x := by
    simp only [field,mul_assoc,integral_const_mul]
  rw [hu]
  field_simp
  linarith only [he]

end Multipole

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Free
end
