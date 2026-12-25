module

public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Pressure.Volume
import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Pressure.Lattice
import ONModel3D.StatisticalMechanics.FixedCenter.Large.Response.Power
import ONModel3D.StatisticalMechanics.FixedCenter.Large.Projection.Rotation
import ONModel3D.StatisticalMechanics.LayerBridge.Capacity.Jensen

/-! The magnetization of the pendants in a small field at zero spontaneous
magnetization, moderate.md, section 6, item 1. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Pressure

open Filter LeeYang PhaseDiagram
open LayerBridge.Capacity (mean_sub_le_log_partition mean_const_mul)

variable {N : ℕ+} {β : ℝ} {a b c : Fin N}

/-- The convexity of the pressure in the field. -/
theorem level_le_pressure (k : ℕ) (s h t : ℝ) : volume k * ((t - h) * level β a b k s h) ≤
    Real.log (partition (dyadicAction β a b k s t)) -
      Real.log (partition (dyadicAction β a b k s h)) := by
  refine le_trans (le_of_eq ?_) (mean_sub_le_log_partition (continuous_dyadic β a b k s h)
    (continuous_dyadic β a b k s t))
  have h1 : (fun σ => dyadicAction β a b k s t σ - dyadicAction β a b k s h σ) =
      fun σ => (t - h) * field a σ := by
    funext σ
    rw [action_field s t, action_field s h]
    ring
  rw [h1, mean_const_mul, level_eq]
  have := (volume_pos k).ne'
  field_simp

theorem exists_small_field (hN : 2 ≤ N.val) (hβ : 0 < β) (hz : spontaneousMagnetization N β = 0)
    (hab : a ≠ b) (hca : c ≠ a) (hcb : c ≠ b) : ∃ C : ℝ, 0 < C ∧ ∀ h : ℝ, 0 < h → h ≤ 1/2 →
      ∀ᶠ k in atTop, level β a b k 0 h ≤ C * h ^ (1/125 : ℝ) := by
  obtain ⟨C, hC, hb⟩ := Large.Response.exists_dyadic_bound hN hβ hz hab hcb hca
    (Large.Projection.projected hβ.le hab hcb hca)
  refine ⟨4 + 4 * C, by positivity, fun h hh h2 => ?_⟩
  filter_upwards [hb (2 * h) (by positivity) (by linarith)] with k hk
  have hV := volume_pos k
  have hr : 0 < h ^ (1/125 : ℝ) := by positivity
  have hrh : h ≤ h ^ (1/125 : ℝ) := by
    have := Real.rpow_le_rpow_of_exponent_ge hh (by linarith) (by norm_num : (1/125 : ℝ) ≤ 1)
    rwa [Real.rpow_one] at this
  have hp : (2 * h) ^ (1/125 : ℝ) ≤ 2 * h ^ (1/125 : ℝ) := by
    rw [Real.mul_rpow (by norm_num) hh.le]
    refine mul_le_mul_of_nonneg_right ?_ hr.le
    have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
      (by norm_num : (1/125 : ℝ) ≤ 1)
    rwa [Real.rpow_one] at this
  have h3 := level_le_pressure (β := β) (a := a) (b := b) k 0 h (2 * h)
  have h4 := level_le_pressure (β := β) (a := a) (b := b) k 0 0 h
  have h5 : 0 ≤ volume k * ((h - 0) * level β a b k 0 0) := by
    have := level_nonneg hβ.le hab k (le_refl 0) (le_refl 0)
    rw [sub_zero]
    positivity
  have h6 : Real.log (partition (dyadicAction β a b k 0 (2 * h))) -
      Real.log (partition (dyadicAction β a b k 0 0)) ≤
        volume k * ((2 * h) ^ 2 + 2 * h * (C * (2 * h) ^ (1/125 : ℝ))) :=
    log_field_le β (dyadicProjection k) a b (by positivity) (by linarith) (by positivity) hk
  have h7 : volume k * (h * level β a b k 0 h) ≤
      volume k * (h * (4 * h + 2 * (C * (2 * h) ^ (1/125 : ℝ)))) := by
    calc
      _ = volume k * ((2 * h - h) * level β a b k 0 h) := by ring
      _ ≤ volume k * ((2 * h) ^ 2 + 2 * h * (C * (2 * h) ^ (1/125 : ℝ))) := by linarith
      _ = _ := by ring
  have h8 := le_of_mul_le_mul_left (le_of_mul_le_mul_left h7 hV) hh
  have h9 := mul_le_mul_of_nonneg_left hp hC.le
  linarith

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Pressure
end
