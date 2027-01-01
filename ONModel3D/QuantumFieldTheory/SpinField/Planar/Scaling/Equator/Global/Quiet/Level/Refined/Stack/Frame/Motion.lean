module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Stack.Frame.Transform
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The rotation varies at a bounded rate, in operator norm. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Stack

namespace Portal

open Set Real Filter Biarc Metric
open Latitude (widths belt)
open Bow.Fan (Chart Wide Sweep radialSize Steady)
open scoped RealInnerProductSpace

variable {C D : ℝ}
namespace Input


private theorem vector_estimate (x : Space) {k : ℝ} (hk : 0 ≤ k)
    (ha : |x 0| ≤ k) (hb : |x 1| ≤ k) (hc : |x 2| ≤ k) : ‖x‖ ≤ 3*k := by
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity),← real_inner_self_eq_norm_sq,dot,
    Matrix.vec3_dotProduct]
  have h (z : ℝ) (hz : |z| ≤ k) : z^2 ≤ k^2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hz 2
  change x 0*x 0 + x 1*x 1 + x 2*x 2 ≤ _
  linarith only [h _ ha,h _ hb,h _ hc,sq_nonneg k]

theorem motion_one (x : Space) :
    ∃ E ≥ (1:ℝ), ∀ᶠ i in (basis C D), ∀ r ∈ widths, ∀ s ∈ widths,
      ‖i.convert r x - i.convert s x‖ ≤ E*|r-s| := by
  have h := convert_bound (C := C) (D := D) (x := fun _ _ => x) (fun j => Bound.const _)
  obtain ⟨A,ha,h₁⟩ := h 0
  obtain ⟨B,hb,h₂⟩ := h 1
  obtain ⟨G,hg,h₃⟩ := h 2
  have hp : 0 < A+B+G := by linarith only [ha,hb,hg]
  refine ⟨3*(A+B+G),by linarith only [ha,hb,hg],?_⟩
  filter_upwards [h₁,h₂,h₃] with i hi hj hl r hr s hs
  rw [mul_assoc]
  apply vector_estimate _ (by positivity)
  · exact (diff hi hr hs).trans (mul_le_mul_of_nonneg_right (by linarith only [hb,hg])
      (abs_nonneg _))
  · exact (diff hj hr hs).trans (mul_le_mul_of_nonneg_right (by linarith only [ha,hg])
      (abs_nonneg _))
  exact (diff hl hr hs).trans (mul_le_mul_of_nonneg_right (by linarith only [ha,hb])
    (abs_nonneg _))

private theorem span (x : Space) :
    x = x 0 • triple 1 0 0 + x 1 • triple 0 1 0 + x 2 • triple 0 0 1 := by
  apply space_ext <;> simp only [PiLp.smul_apply,PiLp.add_apply,smul_eq_mul,
    triple_zero,triple_one,triple_two,mul_zero,mul_one,zero_add,add_zero]

theorem motion :
    ∃ E ≥ (1:ℝ), ∀ᶠ i in (basis C D), ∀ (Q : ℝ → Rigid),
      (∀ r ∈ widths, ∀ x, Q r x = i.convert r x) →
      ∀ r ∈ widths, ∀ s ∈ widths, ∀ x, ‖Q r x - Q s x‖ ≤ E*|r-s| *‖x‖ := by
  obtain ⟨A,ha,h₁⟩ := motion_one (C := C) (D := D) (triple 1 0 0)
  obtain ⟨B,hb,h₂⟩ := motion_one (C := C) (D := D) (triple 0 1 0)
  obtain ⟨G,hg,h₃⟩ := motion_one (C := C) (D := D) (triple 0 0 1)
  refine ⟨A+B+G,by linarith only [ha,hb,hg],?_⟩
  filter_upwards [h₁,h₂,h₃] with i hi hj hl Q he r hr s hs x
  have h (y : Space) (j : Fin 3) (U : ℝ) (hy : ‖i.convert r y-i.convert s y‖ ≤ U*|r-s|) :
      ‖x j • Q r y - x j • Q s y‖ ≤ ‖x‖*(U*|r-s|) := by
    rw [← smul_sub,norm_smul,Real.norm_eq_abs,he r hr,he s hs]
    exact mul_le_mul (component x j) hy (norm_nonneg _) (norm_nonneg _)
  conv_lhs => rw [span x]
  simp only [map_add,map_smul]
  rw [add_sub_add_comm,add_sub_add_comm]
  refine (norm_add_le ..).trans (le_trans (add_le_add
    ((norm_add_le ..).trans (add_le_add (h _ 0 _ (hi r hr s hs)) (h _ 1 _ (hj r hr s hs))))
    (h _ 2 _ (hl r hr s hs))) ?_)
  exact le_of_eq (by ring)

end Input

end Portal

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Stack
end
