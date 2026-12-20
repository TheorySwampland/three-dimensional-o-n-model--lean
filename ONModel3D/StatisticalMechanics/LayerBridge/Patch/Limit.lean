module

public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! First fix a large block and then increase its exterior padding,
os/vector/patch.md, lines 39–56 and os/vector/bridge.md, lines 50–68. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Patch

open Filter
open scoped Topology

private theorem sqrt_atTop : Tendsto Nat.sqrt atTop atTop :=
  tendsto_atTop.mpr fun n => (eventually_ge_atTop (n*n)).mono fun _ h => Nat.le_sqrt.mpr h

theorem tendsto_loss :
    Tendsto (fun l : ℕ => 3 * (2 * (Nat.sqrt l : ℝ) + 1) / (2 * (l : ℝ) + 2))
      atTop (𝓝 0) := by
  have ht : Tendsto (fun l : ℕ => 9 / ((Nat.sqrt l : ℝ) + 1)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one] using
      (tendsto_const_div_atTop_nhds_zero_nat (9 : ℝ)).comp
        ((tendsto_add_atTop_nat 1).comp sqrt_atTop)
  refine squeeze_zero (fun _ => by positivity) (fun l => ?_) ht
  have hs : (Nat.sqrt l : ℝ)^2 ≤ l := by exact_mod_cast Nat.sqrt_le' l
  have hu : (Nat.sqrt l : ℝ) ≤ l := by exact_mod_cast Nat.sqrt_le_self l
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [hs, hu, Nat.cast_nonneg (α := ℝ) l]

theorem patch_limit {δ η C : ℕ → ℝ} {A : ℝ} (hd : Tendsto δ atTop (𝓝 0))
    (he : Tendsto η atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∃ l : ℕ, 0 < l ∧ ∀ᶠ w : ℕ in atTop, 4*l+4 < w ∧
      A * (3 * (2 * (Nat.sqrt l : ℝ) + 1) / (2 * (l : ℝ) + 2) + η (Nat.sqrt l)) +
        C l * δ (w-2*l) ≤ ε := by
  have hl := (tendsto_loss.add (he.comp sqrt_atTop)).const_mul A
  rw [add_zero, mul_zero] at hl
  obtain ⟨l, hp, hx⟩ := ((eventually_gt_atTop 0).and (hl.eventually_lt_const hε)).exists
  refine ⟨l, hp, ?_⟩
  have hw := (hd.comp (tendsto_sub_atTop_nat (2*l))).const_mul (C l)
  rw [mul_zero] at hw
  filter_upwards [eventually_gt_atTop (4*l+4), hw.eventually_lt_const (sub_pos.mpr hx)]
    with w hlarge hy
  exact ⟨hlarge, (lt_sub_iff_add_lt'.mp hy).le⟩

theorem bridge_decay :
    Tendsto (fun w : ℕ => (Real.log (2 * (w : ℝ)))^2 / w) atTop (𝓝 0) := by
  have ht : Tendsto (fun w : ℕ => 2 * (w : ℝ)) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos (by norm_num : (0 : ℝ) < 2)).mpr tendsto_natCast_atTop_atTop
  have hl := ((Real.isLittleO_pow_log_id_atTop (n := 2)).tendsto_div_nhds_zero.comp ht).const_mul 2
  simpa only [Function.comp_def, id_eq, ← mul_div_assoc,
    mul_div_mul_left _ _ (two_ne_zero : (2 : ℝ) ≠ 0), mul_zero] using hl

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Patch
