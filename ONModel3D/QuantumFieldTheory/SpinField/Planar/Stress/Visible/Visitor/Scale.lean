module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Visitor.Region
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Profile

/-!
# Geometry of nested stress shells

The outermost shell has radius `ρ/64`. Every subsequent shell is four
times smaller. In the maximum norm the entire cluster is inside the
ball of radius `ρ/32`, and its points have a common observation radius
proportional to `ρ` at every fixed order.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Visitor

open Critical
open Critical.Interaction hiding radius
open QFTInfra.Foundation
open QFTInfra.CFT hiding special
open Insertion.Radial Filter MeasureTheory
open scoped Topology ContDiff

open Scaling.Collision (norm_le_radius)
open Scaling.Collision.Ring (radius_le_two_norm)

variable {k : ℕ} {ρ : ℝ} {u : Config 2 k}

def scale (j : ℕ) : ℝ := (1/4:ℝ)^j / 64

def width (k : ℕ) (ρ : ℝ) : ℝ := scale k / 100 * ρ

def sites (ρ : ℝ) (u : Config 2 k) : Config 2 k :=
  fun i => (scale i.val * ρ) • u i

def inner (ρ : ℝ) (u : Config 2 k) : Config 2 (k+1) := withCenter (sites ρ u)

theorem scale_pos (j : ℕ) : 0 < scale j := by unfold scale; positivity

theorem scale_succ (j : ℕ) : scale (j+1) = scale j / 4 := by
  unfold scale
  rw [pow_succ]
  ring

theorem scale_anti : Antitone scale := by
  intro i j hij
  exact div_le_div_of_nonneg_right
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) hij) (by norm_num)

theorem scale_le (j : ℕ) : scale j ≤ 1/64 := by
  simpa [scale] using scale_anti (Nat.zero_le j)

theorem width_pos (k : ℕ) (hρ : 0 < ρ) : 0 < width k ρ :=
  mul_pos (div_pos (scale_pos _) (by norm_num)) hρ

theorem width_small (k : ℕ) (hρ : 0 < ρ) : 100 * width k ρ ≤ ρ/64 := by
  unfold width
  linarith only [mul_le_mul_of_nonneg_right (scale_le k) hρ.le]

theorem radius_sites (hρ : 0 < ρ) (hu : u ∈ shell k) (i : Fin k) :
    radius (sites ρ u i) ∈ Set.Icc (scale i.val * ρ) (2 * (scale i.val * ρ)) := by
  have hp := mul_pos (scale_pos i.val) hρ
  rw [sites,Geometry.radius_smul hp.le]
  exact ⟨le_mul_of_one_le_right hp.le (hu i).1,
    (mul_le_mul_of_nonneg_left (hu i).2 hp.le).trans_eq (mul_comm _ _)⟩

theorem inner_le (hρ : 0 < ρ) (hu : u ∈ shell k) (i : Fin (k+1)) :
    ‖inner ρ u i‖ ≤ ρ/32 := by
  cases i using Fin.cases with
  | zero =>
    change ‖(0 : Point 2)‖ ≤ _
    rw [norm_zero]
    positivity
  | succ i =>
    change ‖sites ρ u i‖ ≤ _
    refine (norm_le_radius _).trans ((radius_sites hρ hu i).2.trans ?_)
    linarith only [mul_le_mul_of_nonneg_right (scale_le i.val) hρ.le]

theorem sites_lower (hρ : 0 < ρ) (hu : u ∈ shell k) (i : Fin k) :
    20 * width k ρ < ‖sites ρ u i‖ := by
  have h := mul_le_mul_of_nonneg_right (scale_anti i.isLt.le) hρ.le
  have hp := mul_pos (scale_pos k) hρ
  have ha : scale i.val * ρ ≤ radius (sites ρ u i) := (radius_sites hρ hu i).1
  have hb : radius (sites ρ u i) ≤ 2 * ‖sites ρ u i‖ := radius_le_two_norm _
  unfold width
  linarith only [h,hp,ha,hb]

private theorem radius_move (x y : Point 2) :
    radius x ≤ radius (x-y) + radius y := by
  have he (z : Point 2) : radius z = ‖WithLp.toLp 2 z‖ := by
    simp [radius, EuclideanSpace.norm_eq]
  simp only [he,WithLp.toLp_sub]
  exact norm_le_norm_sub_add _ _

theorem sites_apart (hρ : 0 < ρ) (hu : u ∈ shell k) {i j : Fin k} (hij : i < j) :
    20 * width k ρ < dist (sites ρ u i) (sites ρ u j) := by
  have h := mul_le_mul_of_nonneg_right (scale_anti i.isLt.le) hρ.le
  have hp := mul_pos (scale_pos k) hρ
  have hj := scale_anti (show i.val+1 ≤ j.val from hij)
  rw [scale_succ] at hj
  have ha : scale i.val * ρ ≤ radius (sites ρ u i) := (radius_sites hρ hu i).1
  have hb : radius (sites ρ u j) ≤ 2 * (scale j.val * ρ) := (radius_sites hρ hu j).2
  have hc : radius (sites ρ u i - sites ρ u j) ≤ 2 * ‖sites ρ u i - sites ρ u j‖ :=
    radius_le_two_norm _
  rw [dist_eq_norm]
  unfold width
  linarith only [h,hp,mul_le_mul_of_nonneg_right hj hρ.le,ha,hb,hc,
    radius_move (sites ρ u i) (sites ρ u j)]

def Apart {n : ℕ} (x : Config 2 n) (r : Fin n → ℝ) : Prop :=
  Pairwise (fun i j => 10 * (r i + r j) < dist (x i) (x j))

theorem inner_apart (hρ : 0 < ρ) (hu : u ∈ shell k) :
    Apart (inner ρ u) (fun _ => width k ρ) := by
  intro i j hij
  rw [show 10 * (width k ρ + width k ρ) = 20 * width k ρ by ring]
  cases i using Fin.cases with
  | zero =>
    cases j using Fin.cases with
    | zero => exact (hij rfl).elim
    | succ j =>
      simpa only [inner,withCenter,Fin.cons_zero,Fin.cons_succ,dist_zero_left] using!
        sites_lower hρ hu j
  | succ i =>
    cases j using Fin.cases with
    | zero =>
      simpa only [inner,withCenter,Fin.cons_zero,Fin.cons_succ,dist_zero_right] using!
        sites_lower hρ hu i
    | succ j =>
      simp only [inner,withCenter,Fin.cons_succ]
      rcases lt_or_gt_of_ne (fun h => hij (congrArg Fin.succ h) : i ≠ j) with h|h
      · exact sites_apart hρ hu h
      · rw [dist_comm]; exact sites_apart hρ hu h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Visitor
end
