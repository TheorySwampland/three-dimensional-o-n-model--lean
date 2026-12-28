module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential.Slide.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Three adjacent radial jumps control both the sliding force and work. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential

open Filter MeasureTheory Set
open scoped Topology

namespace Slide

variable {g : ℝ → ℝ → ℝ} {t b d : ℕ → ℝ} {f : ℝ → ℝ} {B : ℝ}

theorem shrink (hd : Tendsto d atTop (𝓝[>] 0)) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun k => r * d k) atTop (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · simpa only [mul_zero] using (hd.mono_right nhdsWithin_le_nhds).const_mul r
  · exact (hd.eventually self_mem_nhdsWithin).mono fun _ hj => mul_pos hr hj

/-- The adjacent-angle radial integral on a compact window. -/
def jump (g : ℝ → ℝ → ℝ) (a : ℕ) (u t : ℝ) :=
  |∫ s in band a, g u (t + s) - g (2 * u) (t + s)|

/-- The two doublings in the force comparison and one additional
doubling for the work at total turn 2u. -/
def cost (g : ℝ → ℝ → ℝ) (a : ℕ) (u t : ℝ) :=
  jump g a u t + jump g a (2 * u) t + jump g a (4 * u) t

theorem jump_nonneg (g : ℝ → ℝ → ℝ) (a : ℕ) (u t : ℝ) :
    0 ≤ jump g a u t := abs_nonneg _

private theorem jump_le (h : Profile g t f B) {u : ℝ} (hu : 0 < u)
    (hv : 2 * u ≤ B) (a : ℕ) (s : ℝ) :
    jump g a u s ≤ mass a (fun r => g u (s + r) - f r) +
      mass a (fun r => g (2 * u) (s + r) - f r) := by
  have h₁ := h.integrable u ⟨hu, by linarith only [hu, hv]⟩ s a
  have h₂ := h.integrable (2 * u) ⟨mul_pos zero_lt_two hu, hv⟩ s a
  have hf := h.limit_integrable a
  unfold jump mass
  apply le_trans _ (add_le_add (abs_integral_le_integral_abs (μ := volume.restrict (band a))
    (f := fun r => g u (s + r) - f r))
    (abs_integral_le_integral_abs (f := fun r => g (2 * u) (s + r) - f r)))
  rw [integral_sub h₁ h₂, integral_sub h₁ hf, integral_sub h₂ hf]
  simpa only [sub_sub_sub_cancel_right] using
    abs_sub ((∫ r in band a, g u (s + r)) - ∫ r in band a, f r)
      ((∫ r in band a, g (2 * u) (s + r)) - ∫ r in band a, f r)

theorem Profile.jump_limit (h : Profile g t f B) (hd : Tendsto d atTop (𝓝[>] 0)) (a : ℕ) :
    Tendsto (fun z : ℕ × ℕ => jump g a (d z.1) (t z.2)) angles (𝓝 0) := by
  have hd' := shrink hd zero_lt_two
  have hh := (h.limit d hd a).add (h.limit _ hd' a)
  rw [add_zero] at hh
  refine squeeze_zero' (.of_forall fun _ => abs_nonneg _) ?_ hh
  rw [eventually_curry_iff]
  filter_upwards [hd.eventually self_mem_nhdsWithin,
    (hd'.mono_right nhdsWithin_le_nhds).eventually_le_const h.positive] with k hk hk'
  exact .of_forall fun i => jump_le h hk hk' a (t i)

/-- The finite number of angle multiples allows a separate mesh
threshold at each one. No common bound on all the finer jumps is used. -/
theorem Profile.cost_limit (h : Profile g t f B)
    (hd : Tendsto d atTop (𝓝[>] 0)) (a : ℕ) :
    Tendsto (fun z : ℕ × ℕ => cost g a (d z.1) (t z.2)) angles (𝓝 0) := by
  simpa only [cost, zero_add] using ((h.jump_limit hd a).add
    (h.jump_limit (shrink hd zero_lt_two) a)).add
      (h.jump_limit (shrink hd (show (0 : ℝ) < 4 by norm_num)) a)

end Slide

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential
end
