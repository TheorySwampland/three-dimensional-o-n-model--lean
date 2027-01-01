module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Exact.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Fan.Circle
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! All disks forming a prefix contain the origin strictly. The
aperture of the clipping disk also changes, covering the motion of
its center under a common dilation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Exact

open Set Metric Real
open scoped Pointwise

variable {u w p q a b r t s : ℝ} {n j k N : ℕ} {e z : ℂ} {E F : Set ℂ}

/-- Strict nesting, including the boundary after shrinking. -/
def Shrinks (E : Set ℂ) := ∀ (a b : ℝ), 0 < a → a < b → closure (a • E) ⊆ b • E

theorem offset (e : ℂ) (h : a < b) :
    dist (a • e) (b • e) = (b-a)*‖e‖ := by
  rw [dist_comm,dist_eq_norm,← sub_smul,norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr h.le)]

theorem within (ha : 0 < a) (hab : a < b) (h : a*r + (b-a)*‖e‖ < b*w) :
    closure (a • ball e r) ⊆ b • ball e w := by
  rw [smul_ball ha.ne',smul_ball (ha.trans hab).ne',
    Real.norm_of_nonneg ha.le,Real.norm_of_nonneg (ha.trans hab).le]
  intro z hz
  refine mem_ball.mpr ((dist_triangle z (a • e) _).trans_lt ?_)
  rw [offset _ hab]
  exact lt_of_le_of_lt (add_le_add
    (mem_closedBall.mp (closure_ball_subset_closedBall hz)) le_rfl) h

theorem disk (he : ‖e‖ < r) : Shrinks (ball e r) := by
  intro a b ha hab
  exact within ha hab (by linarith only [mul_lt_mul_of_pos_left he (sub_pos.mpr hab)])

theorem Shrinks.inter (h : Shrinks E) (g : Shrinks F) : Shrinks (E ∩ F) := by
  intro a b ha hab
  rw [smul_set_inter₀ ha.ne',smul_set_inter₀ (ha.trans hab).ne']
  exact subset_inter ((closure_mono inter_subset_left).trans (h a b ha hab))
    ((closure_mono inter_subset_right).trans (g a b ha hab))

theorem Shrinks.union (h : Shrinks E) (g : Shrinks F) : Shrinks (E ∪ F) := by
  intro a b ha hab
  rw [smul_set_union,smul_set_union,closure_union]
  exact union_subset_union (h a b ha hab) (g a b ha hab)

theorem sweep (t : ℝ) : Shrinks (Fan.sweep t) := by
  have ht : (1:ℝ) < sqrt 2 := lt_sqrt_of_sq_lt (by norm_num)
  have h₁ : Shrinks Fan.entry := disk (by rwa [Complex.norm_I])
  have h₂ : Shrinks (Fan.exit t) := disk (by rwa [norm_neg,norm_mul,Fan.unit,Complex.norm_I,one_mul])
  unfold Fan.sweep
  split
  · intro a b _ _
    simp
  split
  · intro a b ha hab
    rw [smul_set_univ₀ (ha.trans hab).ne']
    exact subset_univ _
  split
  · exact h₁.inter h₂
  exact h₁.union h₂

theorem region (h : Fan.Strip p q u) (t : ℝ) : Shrinks (Fan.region p q t) :=
  (disk (e := 0) (by rw [norm_zero]; exact h.core)).union
    ((disk (e := 0) (by rw [norm_zero]; exact h.core.trans_le h.order)).inter (sweep _))

theorem window (hu : u ∈ Ioc (0:ℝ) (1/8)) (hs : s ∈ Ioo (1:ℝ) 2)
    (ht : t ∈ Ioo (1:ℝ) 2) (hst : s < t) (hw : u ≤ Fan.width k n) (j : ℕ) :
    closure (scale u t • Fan.window k (multiplier t) n j) ⊆
      scale u s • Fan.window k (multiplier s) n j := by
  refine within (positive hu ht) (decreasing hu.1 hst) ?_
  rw [Fan.unit,mul_one]
  exact enlargement hu hs ht hst hw

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Exact
end
