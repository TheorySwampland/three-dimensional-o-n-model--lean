module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Source.Sphere
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Subtracting the one-sided energy removes the volume term exactly.
The pressure constant survives with no change of normalization. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Source

open Filter Real Set
open scoped Topology

/-- Excess of the sourced hemisphere relative to its vacuum. -/
def hemisphere (ν : ℝ) (F : ℝ → ℝ) (t : ℝ) : ℝ :=
  F t - (t * deriv F t) / (3 * ν)

variable {F M : ℝ → ℝ} {ν a b A t f : ℝ}

theorem hemisphere_bound (hν : 0 < ν)
    (hF : |F t - leading ν a b t - f| ≤ A * t ^ (-ν))
    (hD : |t * deriv F t - (3 * ν * a * t ^ (3 * ν) + ν * b * t ^ ν)| ≤
      ν * A * t ^ (-ν)) :
    |hemisphere ν F t - (f + 2 / 3 * b * t ^ ν)| ≤ 4 / 3 * A * t ^ (-ν) := by
  have h : hemisphere ν F t - (f + 2 / 3 * b * t ^ ν) =
      (F t - leading ν a b t - f) -
        (t * deriv F t - (3 * ν * a * t ^ (3 * ν) + ν * b * t ^ ν)) / (3 * ν) := by
    rw [hemisphere, leading]
    field_simp
    ring
  rw [h]
  refine (abs_sub _ _).trans ?_
  have hp : 0 < 3 * ν := mul_pos (by norm_num) hν
  rw [abs_div, abs_of_pos hp]
  apply (add_le_add hF (div_le_div_of_nonneg_right hD hp.le)).trans_eq
  field_simp
  ring

/-- One and the same finite part in the three-sphere free energy and
the energy-corrected hemisphere. -/
theorem hemisphere_limit (hν : 0 < ν) (hA : 0 ≤ A)
    (hd : ∀ᶠ t : ℝ in atTop,
      HasDerivAt F (t ^ (3 * ν - 1) * M (t ^ (-2 * ν))) t)
    (hb : ∀ᶠ s : ℝ in 𝓝[>] 0, |M s - (3 * ν * a + ν * b * s)| ≤ ν * A * s ^ 2) :
    ∃ f : ℝ, Tendsto (fun x => F x - leading ν a b x) atTop (𝓝 f) ∧
      ∀ᶠ t in atTop, |hemisphere ν F t - (f + 2 / 3 * b * t ^ ν)| ≤
        4 / 3 * A * t ^ (-ν) := by
  obtain ⟨f,hf,hu⟩ := sphere hν hA hd hb
  exact ⟨f, hf, hu.mono fun _ h => hemisphere_bound hν h.1 h.2⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Source
end
