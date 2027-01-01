module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Stack.Frame.Statement
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Pencil.Band
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Biarc.Meridian
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Send the two marked ends in the local chart to the contact points
of the standard pair of circular caps. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Stack.Guide

open Set Metric Real Biarc
open Bow.Fan (Chart Wide Sweep radialSize)
open Latitude (widths belt)
open Portal (place)
open scoped Pointwise RealInnerProductSpace

variable {a b C h s r j θ : ℝ} {X Y : ℝ → Set ℂ} {g : Chart}
    {F : ℂ} {Q : Portal.Rigid}

def orient (s : ℝ) (x : Space) := triple
  (cos s*x 0+sin s*x 2) (x 1) (sin s*x 0-cos s*x 2)

theorem twice (s : ℝ) (x : Space) : orient s (orient s x) = x := by
  apply space_ext
  · simp only [orient,triple_zero,triple_two]
    linear_combination x 0 * sin_sq_add_cos_sq s
  · rfl
  · simp only [orient,triple_zero,triple_two]
    linear_combination x 2 * sin_sq_add_cos_sq s

def turn (s : ℝ) : Portal.Rigid where
  toFun := orient s
  invFun := orient s
  left_inv := twice s
  right_inv := twice s
  map_add' x y := by
    apply space_ext <;> simp only [orient,PiLp.add_apply,triple_zero,triple_one,triple_two] <;> ring
  map_smul' c x := by
    apply space_ext <;>
      simp only [orient,PiLp.smul_apply,triple_zero,triple_one,triple_two,
        RingHom.id_apply,smul_eq_mul] <;> ring
  norm_map' x := by
    change ‖orient s x‖ = ‖x‖
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
      ← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,dot,dot,
      Matrix.vec3_dotProduct,Matrix.vec3_dotProduct]
    simp only [orient,triple_zero,triple_one,triple_two]
    linear_combination ((x 0)^2+(x 2)^2) * sin_sq_add_cos_sq s

theorem turn_symm (s : ℝ) : (turn s).symm = turn s := by ext; rfl

theorem turn_zero (s : ℝ) (x : Space) : turn s x 0 = cos s*x 0+sin s*x 2 := rfl

theorem turn_one (s : ℝ) (x : Space) : turn s x 1 = x 1 := rfl

theorem turn_two (s : ℝ) (x : Space) : turn s x 2 = sin s*x 0-cos s*x 2 := rfl

theorem height (hs : s ∈ widths) (ha : a ∈ Ioc 0 (1/10^20:ℝ)) (j : ℝ) :
    4/5 ≤ turn s (triple √(1-a^2) j 0) 0 := by
  have hp : Pencil.Small a := ⟨ha.1,by linarith only [ha.2]⟩
  have hf := (Pencil.band hs).cos_range
  rw [turn_zero,triple_zero,triple_two,mul_zero,add_zero]
  exact (show (4:ℝ)/5 ≤ 85/100*(999/1000) by norm_num).trans
    (mul_le_mul hf.1 hp.level_bounds.1 (by norm_num) (by linarith only [hf.1]))

theorem anchor (hs : s ∈ widths) (ha : a ∈ Ioc 0 (1/10^20:ℝ)) (_hj : |j| = a) :
    -(3/4:ℝ) ≤ turn s (triple √(1-a^2) j 0) 0 :=
  (by norm_num : -(3/4:ℝ) ≤ 4/5).trans (height hs ha j)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Stack.Guide
end
