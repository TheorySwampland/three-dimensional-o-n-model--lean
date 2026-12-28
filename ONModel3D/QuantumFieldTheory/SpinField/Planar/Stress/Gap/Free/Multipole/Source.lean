module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tier.Definition

/-!
# A shrinking source for an isolated singularity

A source lies within twice its radius. Its third absolute moment tends
to zero. Away from the singularity the potential of this source gives
the singular part of the response.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Free

open Filter Tier
open scoped Topology InnerProductSpace

namespace Multipole

open MeasureTheory

def moment (u : Space → ℝ) := ∫ x, |u x| * ‖x‖^3

def field (u : Space → ℝ) (y : Space) := ∫ x, u x * ‖x-y‖⁻¹

structure Source (u : ℝ → Space → ℝ) : Prop where
  cont : ∀ᶠ r in 𝓝[>] (0 : ℝ), Continuous (u r)
  compact : ∀ᶠ r in 𝓝[>] (0 : ℝ), HasCompactSupport (u r)
  outside : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ x, 2*r < ‖x‖ → u r x = 0
  decay : Tendsto (fun r => moment (u r)) (𝓝[>] 0) (𝓝 0)

variable {g : Space → ℝ} {r : ℝ} {y : Space}

theorem integrable_kernel (hc : Continuous g) (hk : HasCompactSupport g)
    (hz : ∀ᶠ x in 𝓝 y, g x = 0) :
    Integrable (fun x => g x * ‖x-y‖⁻¹) := by
  have he : Continuous (fun x => g x * ‖x-y‖⁻¹) := by
    rw [continuous_iff_continuousAt]
    intro z
    by_cases h : z = y
    · subst z
      refine (continuousAt_const (y := (0 : ℝ))).congr ?_
      filter_upwards [hz] with x hx
      simp [hx]
    exact hc.continuousAt.mul ((continuousAt_id.sub continuousAt_const).norm.inv₀
      (norm_ne_zero_iff.mpr (sub_ne_zero.mpr h)))
  exact he.integrable_of_hasCompactSupport hk.mul_right

theorem integrable_moment (hc : Continuous g) (hk : HasCompactSupport g) :
    Integrable (fun x => |g x| * ‖x‖^3) :=
  (hc.abs.mul (continuous_norm.pow 3)).integrable_of_hasCompactSupport hk.abs.mul_right

theorem Source.away {u : ℝ → Space → ℝ} (hs : Source u) (hy : y ≠ 0) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ x in 𝓝 y, u r x = 0 := by
  filter_upwards [hs.outside,Ioo_mem_nhdsGT (half_pos (norm_pos_iff.mpr hy))] with r hr h
  have h' : 2*r < ‖y‖ := by linarith [h.2]
  filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds h')] with x hx
  exact hr x hx

end Multipole

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Free
end
