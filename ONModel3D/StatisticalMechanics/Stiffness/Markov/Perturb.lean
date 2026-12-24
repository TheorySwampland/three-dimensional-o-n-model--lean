module

public import ONModel3D.StatisticalMechanics.Stiffness.Color.Path
public import ONModel3D.StatisticalMechanics.Stiffness.Markov.Rest
public import ONModel3D.StatisticalMechanics.ExternalField.Mixed.Increment
import Mathlib.Tactic

/-! The kernel of the marked open paths changes at most by a factor which is
exponential in the total change of the fields. A covariance bound by this
kernel therefore controls the mixed increment of the logarithm of the
partition function when the fields change on two separate sets of sites. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Markov

open Function MeasureTheory LeeYang
open Predict (action vacuum openKernel openPath joined radius total continuous_vacuum
  vacuum_nonneg vacuum_pos openPath_nonneg openKernel_nonneg radius_nonneg norm_joined
  integrable_total)
open scoped InnerProductSpace

variable {V : Type*} [Fintype V] {N : ℕ+} {J : V → V → ℝ} {h k : V → SpinSpace N}

theorem action_add (J : V → V → ℝ) (h p y : V → SpinSpace N) :
    action J (h + p) y = action J h y + ∑ x, ⟪p x,y x⟫_ℝ := by
  simp only [action,Pi.add_apply,inner_add_left,Finset.sum_add_distrib]
  ring

theorem vacuum_le (J : V → V → ℝ) (h p : V → SpinSpace N) (r : V → ℝ) :
    vacuum J (h + p) r ≤ Real.exp (∑ x, ‖p x‖ * |r x|) * vacuum J h r := by
  have h₁ : total J (h + p) (fun _ => 1) r ≤
      Real.exp (∑ x, ‖p x‖ * |r x|) * total J h (fun _ => 1) r := by
    rw [total,total,← integral_const_mul]
    refine integral_mono (integrable_total continuous_const r)
      ((integrable_total continuous_const r).const_mul _) fun σ => ?_
    dsimp only
    rw [one_mul,one_mul,← Real.exp_add,action_add,add_comm]
    refine Real.exp_le_exp.mpr (add_le_add (Finset.sum_le_sum fun x _ => ?_) le_rfl)
    exact (real_inner_le_norm _ _).trans_eq (by rw [norm_joined])
  change radius N r * _ ≤ _ * (radius N r * _)
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left h₁ (radius_nonneg r)

variable [DecidableEq V]

/-- The kernel of the marked paths is stable under a change of the fields. -/
theorem openKernel_le (hJ : ∀ x y, 0 ≤ J x y) (h p : V → SpinSpace N) (i j : V) :
    openKernel J (h + p) i j ≤ Real.exp (2 * ∑ x, ‖p x‖) * openKernel J h i j := by
  let c := Real.exp (∑ x, ‖p x‖)
  have hc : 0 < c := Real.exp_pos _
  have h₁ : openPath J (h + p) i j 1 ≤ c * openPath J h i j 1 := by
    have h₂ := Color.path_le_mul (J := J) (J' := J) (g := Mark.pin (vacuum J h) j)
      (g' := Mark.pin (vacuum J (h + p)) j) (ρ := fun r => Real.exp (∑ x, ‖p x‖ * |r x|)) hJ
      (fun _ _ => le_rfl) (fun i => Mark.continuous_pin continuous_vacuum j i)
      (fun i => Mark.continuous_pin continuous_vacuum j i) (Predict.pin_vacuum_nonneg j)
      (fun r _ => (Real.exp_pos _).le) (fun r hr i t ht => ?_) (fun x r _ => ?_) i (r := 1)
        fun _ => zero_le_one
    · simp only [Pi.one_apply,abs_one,mul_one] at h₂
      exact h₂
    · refine Real.exp_le_exp.mpr (Finset.sum_le_sum fun x _ =>
        mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
      by_cases hx : x = i
      · subst hx
        rw [update_self,abs_of_nonneg ht.1,abs_of_nonneg (hr x)]
        exact ht.2
      · rw [update_of_ne hx]
    · unfold Mark.pin
      split_ifs
      · exact vacuum_le J h p r
      · rw [mul_zero]
  have h₂ : vacuum J h 1 ≤ c * vacuum J (h + p) 1 := by
    have h₃ := vacuum_le J (h + p) (-p) 1
    simpa only [add_neg_cancel_right,Pi.neg_apply,norm_neg,Pi.one_apply,abs_one,mul_one] using h₃
  have hz : 0 < vacuum J h 1 := vacuum_pos fun x => by simp
  have hz' : 0 < vacuum J (h + p) 1 := vacuum_pos fun x => by simp
  rw [openKernel,openKernel,div_le_iff₀ hz']
  have h₃ := openPath_nonneg (h := h) hJ i j 1
  calc _ ≤ c * openPath J h i j 1 := h₁
    _ = c * (openPath J h i j 1 / vacuum J h 1) * vacuum J h 1 := by field_simp
    _ ≤ c * (openPath J h i j 1 / vacuum J h 1) * (c * vacuum J (h + p) 1) :=
        mul_le_mul_of_nonneg_left h₂ (by positivity)
    _ = _ := by
        rw [two_mul,Real.exp_add]
        ring

/-- The weight of all spins in the fields `h`. -/
def spins (J : V → V → ℝ) (h : V → SpinSpace N) (σ : V → Spin N) : ℝ := action J h (vectors σ)

omit [DecidableEq V] in
theorem continuous_spins (J : V → V → ℝ) (h : V → SpinSpace N) : Continuous (spins J h) :=
  Predict.continuous_action.comp continuous_vectors

/-- A linear reading of all spins. -/
def linear (p : V → SpinSpace N) (σ : V → Spin N) : ℝ := ∑ x, ⟪p x,(σ x).val⟫_ℝ

omit [DecidableEq V] in
theorem continuous_linear (p : V → SpinSpace N) : Continuous (linear p) :=
  continuous_finsetSum _ fun x _ => continuous_const.inner
    (continuous_subtypeVal.comp (continuous_apply x))

omit [DecidableEq V] in
theorem spins_add (J : V → V → ℝ) (h p : V → SpinSpace N) (σ : V → Spin N) :
    spins J (h + p) σ = spins J h σ + linear p σ := action_add J h p _

/-- The covariances of single spins are bounded by the marked paths. -/
def HasPathBound (N : ℕ+) (J : V → V → ℝ) : Prop :=
  ∀ (h : V → SpinSpace N) (u v : SpinSpace N) (x y : V), x ≠ y →
    |covariance (spins J h) (fun σ => ⟪u,(σ x).val⟫_ℝ) (fun σ => ⟪v,(σ y).val⟫_ℝ)| ≤
      ‖u‖ * ‖v‖ * openKernel J h x y

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Markov
end
