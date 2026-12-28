module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Definition

/-! Move from fixed physical probe radii to arbitrary integer cut
radii with the requested physical limit. The bounds absorb rounding
before the observation radius tends to zero or infinity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior

open Filter MeasureTheory StatisticalMechanics
open Stress.Fixed (Observable IsBoundedObservable prediction)
open Source (density)
open Wall (vacuum)
open scoped Topology

variable {ι κ : Type*} {l : Filter ι} {m : Filter κ} {N : ι → ℕ}
  {V : ℝ → κ → ι → Wall.Observable} {d C L s : ℝ}

variable {r : ℕ → ℕ}

theorem outside (hs : 0 < s) (hr : Tendsto (fun n => (r n : ℝ) / n) atTop (𝓝 s)) :
    ∀ᶠ n in atTop, r n < ⌊(2 * s) * n⌋₊ := by
  have h : Tendsto (fun n : ℕ => (⌊(2 * s) * n⌋₊ : ℝ) / n) atTop (𝓝 (2 * s)) :=
    (tendsto_nat_floor_mul_div_atTop (by positivity : 0 ≤ 2 * s)).comp tendsto_natCast_atTop_atTop
  filter_upwards [hr.eventually_lt h (by linarith),eventually_gt_atTop 0] with n hn hn'
  exact_mod_cast (div_lt_div_iff_of_pos_right (by positivity : (0:ℝ) < n)).mp hn

theorem inside (hs : 0 < s) (hr : Tendsto (fun n => (r n : ℝ) / n) atTop (𝓝 s)) :
    ∀ᶠ n : ℕ in atTop, 4 * ⌊(s / 8) * n⌋₊ ≤ r n := by
  have h : Tendsto (fun n : ℕ => (⌊(s / 8) * n⌋₊ : ℝ) / n) atTop (𝓝 (s / 8)) :=
    (tendsto_nat_floor_mul_div_atTop (by positivity : 0 ≤ s / 8)).comp tendsto_natCast_atTop_atTop
  filter_upwards [(h.const_mul 4).eventually_lt hr (by linarith),eventually_gt_atTop 0]
    with n hn hn'
  rw [← mul_div_assoc] at hn
  exact_mod_cast (div_le_div_iff_of_pos_right (by positivity : (0:ℝ) < n)).mp hn.le

theorem distant (hs : 0 < s) (hr : Tendsto (fun n => (r n : ℝ) / n) atTop (𝓝 s)) :
    ∀ᶠ n : ℕ in atTop, {x : Site | 2 * s * n ≤ ‖x‖} ⊆ Source.far (r n) := by
  filter_upwards [hr.eventually_le_const (show s < 4 * s / 3 by linarith),
    eventually_gt_atTop 0] with n h hn x hx
  change 3 * (r n : ℝ) ≤ 2 * ‖x‖
  change 2 * s * n ≤ ‖x‖ at hx
  linarith only [hx,(div_le_iff₀ (by positivity : (0:ℝ) < n)).mp h]

theorem lift (hn : Tendsto N l atTop) :
    Tendsto (fun z : ℝ × κ × ι => N z.2.2) (limits l m) atTop :=
  hn.comp ((tendsto_snd.mono_left curry_le_prod).comp (tendsto_snd.mono_left curry_le_prod))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior
end
