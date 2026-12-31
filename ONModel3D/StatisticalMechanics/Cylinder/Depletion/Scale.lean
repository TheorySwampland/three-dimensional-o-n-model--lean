module

public import ONModel3D.StatisticalMechanics.Cylinder.Resistance.Range
import ONModel3D.StatisticalMechanics.Cylinder.Shape.Prism
import ONModel3D.StatisticalMechanics.Cylinder.Skew.Window
import ONModel3D.StatisticalMechanics.Cylinder.Typical.Prism
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Every logarithmic comparison box embeds in the prism. Throughout
the enlarged window the applied field per site tends uniformly to zero. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Depletion

open Filter PhaseDiagram
open Sign (Space period)
open scoped Topology

theorem eventual_chart (r : ℕ) [NeZero r] (D : ℝ) :
    ∀ᶠ L in Shape.widths, ∀ n : ℕ, n ≤ D * Real.log L.val →
      Set.InjOn (period r L) (box (5*n+2) : Set Site) := by
  have h := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
    Skew.width_limit).const_mul D
  rw [mul_zero] at h
  filter_upwards [h.eventually_lt_const (by norm_num : (0:ℝ) < 1/20),
    Skew.width_limit.eventually_gt_atTop 8] with L hL hL' n hn
  change D * (Real.log L.val / L.val) < 1/20 at hL
  change (8:ℝ) < L.val at hL'
  rw [← mul_div_assoc,div_lt_iff₀ (Shape.width_pos L)] at hL
  have hs : 2*(5*n+2) < L.val := by
    exact_mod_cast (show (2:ℝ)*(5*n+2) < L.val by linarith only [hL',hL,hn])
  intro x hx y hy he
  apply Typical.identify (Nat.le_mul_of_pos_left L.val (NeZero.pos r)) _ he
  intro k
  have ha := (Pressure.box_mem_iff ..).mp hx k
  have hb := (Pressure.box_mem_iff ..).mp hy k
  push_cast at ha hb
  omega

theorem eventual_small (r : ℕ) [NeZero r] {κ : ℝ} (hκ : 0 < κ) :
    ∀ᶠ L in Shape.widths, ∀ h : ℝ, h * Fintype.card (Space r L) ≤ Resistance.wide L →
      h ≤ κ := by
  filter_upwards [Skew.width_limit.eventually_ge_atTop (1/κ)] with L hL h hh
  have h₁ : (1:ℝ) ≤ L.val := by exact_mod_cast L.pos
  have h₂ : (1:ℝ) ≤ r := by exact_mod_cast NeZero.pos r
  have he : 1 ≤ L.val * κ := (div_le_iff₀ hκ).mp hL
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < Fintype.card (Space r L) by positivity)
  refine hh.trans ?_
  rw [Resistance.wide,Shape.card_period]
  calc
    _ ≤ (L.val:ℝ)^2 := by
      rw [sq]
      exact mul_le_mul_of_nonneg_left (Real.sqrt_le_self_iff.mpr (.inr h₁)) (Nat.cast_nonneg _)
    _ ≤ (L.val:ℝ)^2 * (L.val * κ) := le_mul_of_one_le_right (sq_nonneg _) he
    _ = κ * (L.val:ℝ)^3 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by positivity) h₂) hκ.le

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Depletion
