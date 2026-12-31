module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Decay.Shape
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Flux.Bound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The ratio between the two inverse length factors controls the pulled cutoff even far from the base point. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Decay

open Filter Real Set
open QFTInfra.Foundation (Point radius)
open Equator.Quiet.Profile.Insertion (cut cut_mem)
open scoped Topology

variable {g : Point 2 → Point 2} {k : Point 2 → ℝ} {x : Point 2}
    {C r : ℝ} {R : Point 2 → ℝ}

def pull (g : Point 2 → Point 2) (k : Point 2 → ℝ) (x : Point 2) (r : ℝ) (y : Point 2) :=
  if 0 < k (x+y) then cut (k x*r) (g (x+y) - g x) else 0

def Distorts (g : Point 2 → Point 2) (k : Point 2 → ℝ) : Prop :=
  ∀ x, 0 < k x → ∃ C > (0:ℝ), ∀ᶠ r in 𝓝[>] (0:ℝ),
    Shape r (pull g k x r) ∧ ∀ y, |pull g k x r y - cut r y| ≤ C*r

structure RatioAt (g : Point 2 → Point 2) (k : Point 2 → ℝ) (x : Point 2)
    (R : Point 2 → ℝ) : Prop where
  domain : ∀ y, 0 < k (x+y) ↔ 0 < R y
  form : ∃ v : Point 2, ∃ b : ℝ, ∀ y, R y = 1 + v ⬝ᵥ y + b*(y ⬝ᵥ y)
  metric : ∀ y, 0 < R y → radius (g (x+y)-g x)^2 = k x ^ 2 * radius y^2 / R y

theorem RatioAt.continuous (h : RatioAt g k x R) : Continuous R := by
  obtain ⟨v,b,he⟩ := h.form
  rw [funext he]
  unfold dotProduct
  fun_prop

theorem RatioAt.bound (h : RatioAt g k x R) :
    ∃ C > (0:ℝ), ∀ y, |R y - 1| ≤ C * (‖y‖ + ‖y‖^2) := by
  obtain ⟨v,b,he⟩ := h.form
  let C := 1 + 3*‖v‖ + 3*|b|
  refine ⟨C,by unfold C; positivity,fun y => ?_⟩
  rw [he,add_assoc,add_sub_cancel_left,mul_add]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · exact (Stress.Fixed.Construction.Response.Flux.abs_dot_le v y).trans
      (mul_le_mul_of_nonneg_right (by unfold C; linarith only [abs_nonneg b]) (norm_nonneg _))
  rw [abs_mul]
  refine (mul_le_mul_of_nonneg_left
    (Stress.Fixed.Construction.Response.Flux.abs_dot_le y y) (abs_nonneg b)).trans ?_
  rw [show |b| * (3*‖y‖*‖y‖) = 3*|b| * ‖y‖^2 by ring]
  exact mul_le_mul_of_nonneg_right (by unfold C; linarith only [norm_nonneg v]) (sq_nonneg _)

theorem transition_lipschitz :
    ∃ K > (0 : ℝ), ∀ x y, |smoothTransition x - smoothTransition y| ≤ K * |x - y| := by
  have hc : ContDiffOn ℝ 1 smoothTransition (Icc 0 1) := smoothTransition.contDiff.contDiffOn
  obtain ⟨K,hK⟩ := hc.exists_lipschitzOnWith one_ne_zero (convex_Icc _ _) isCompact_Icc
  refine ⟨K+1,by positivity,fun x y => ?_⟩
  let f := Set.projIcc (0 : ℝ) 1 zero_le_one
  have hh := hK.dist_le_mul _ (f x).2 _ (f y).2
  simp only [f,Real.dist_eq,smoothTransition.projIcc] at hh
  exact hh.trans (mul_le_mul (le_add_of_nonneg_right zero_le_one)
    (Set.abs_projIcc_sub_projIcc zero_le_one) (abs_nonneg _) (by positivity))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Decay
end
