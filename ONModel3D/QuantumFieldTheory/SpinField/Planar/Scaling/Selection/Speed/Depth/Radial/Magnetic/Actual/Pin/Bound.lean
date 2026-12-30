module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Pin.State
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Uniform discounted bounds on the lifted state and its measured
coefficient. The input is only a finite table of sources. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Pin

open Meet.Green Meet.Resolvent

variable {H E X : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {T : H →L[ℝ] H} {P : H →L[ℝ] X} {ρ C : ℝ}
    {M : Mode T (ContinuousLinearMap.id ℝ H) P ρ C} {F : E →L[ℝ] H} {R : H →L[ℝ] E}
    {n : ℕ} {W : ℤ → ℕ → E →L[ℝ] E}
    {γ : ℝ}

def stateCost (γ ρ C : ℝ) (P : H →L[ℝ] X) (F : E →L[ℝ] H) :=
  cost γ ρ C ‖P‖ * (1 + ‖F‖)

def coeffCost (γ ρ C : ℝ) (P : H →L[ℝ] X) (F : E →L[ℝ] H) (R : H →L[ℝ] E) :=
  ‖R‖ * stateCost γ ρ C P F + 1

theorem stateCost_nonneg (hγ : 0 < γ) (hρ : γ < ρ) (hC : 0 ≤ C) :
    0 ≤ stateCost γ ρ C P F :=
  mul_nonneg (cost_nonneg hγ hρ hC (norm_nonneg P)) (by positivity)

theorem coeffCost_pos (hγ : 0 < γ) (hρ : γ < ρ) (hC : 0 ≤ C) :
    0 < coeffCost γ ρ C P F R :=
  add_pos_of_nonneg_of_pos (mul_nonneg (norm_nonneg _) (stateCost_nonneg hγ hρ hC)) one_pos

theorem drive_tilt (F : E →L[ℝ] H) (γ : ℝ) (f : Source X E n) :
    drive X F n (tilt X E (interval n) γ f) = tilt X H (interval n) γ (drive X F n f) := by
  refine Prod.ext rfl (funext fun j => ?_)
  exact map_smul F (discount γ j.val) (f.2 j)

theorem drive_bound (F : E →L[ℝ] H) (f : Source X E n) :
    ‖drive X F n f‖ ≤ (1 + ‖F‖) * ‖f‖ := by
  rw [Prod.norm_def (drive X F n f),add_mul,one_mul]
  apply max_le
  · exact (show ‖f.1‖ ≤ ‖f‖ by rw [Prod.norm_def f]; exact le_max_left _ _).trans
      (le_add_of_nonneg_right (by positivity))
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
  exact (F.le_opNorm_of_le ((norm_le_pi_norm f.2 i).trans
    (show ‖f.2‖ ≤ ‖f‖ by rw [Prod.norm_def f]; exact le_max_right _ _))).trans
      (le_add_of_nonneg_left (norm_nonneg _))

theorem input_bound (g : Source X E n) (γ : ℝ) (i : ℤ) :
    ‖input X E n i (tilt X E (interval n) γ g)‖ ≤ ‖g‖ * discount γ i := by
  by_cases hi : i ∈ interval n
  · rw [input_mem _ hi]
    change ‖discount γ i • g.2 ⟨i,hi⟩‖ ≤ _
    rw [norm_smul_of_nonneg (discount_pos _ _).le,mul_comm]
    exact mul_le_mul_of_nonneg_right ((norm_le_pi_norm g.2 _).trans
      (show ‖g.2‖ ≤ ‖g‖ by rw [Prod.norm_def g]; exact le_max_right _ _)) (discount_pos _ _).le
  rw [input,dite_eq_right hi,_root_.zero_apply,norm_zero]
  exact mul_nonneg (norm_nonneg _) (discount_pos _ _).le

theorem state_bound (hγ : 0 < γ) (hρ : γ < ρ) (hC : 0 ≤ C) (f : Source X E n) (i : ℤ) :
    ‖state M F n i (tilt X E (interval n) γ f)‖ ≤ stateCost γ ρ C P F * ‖f‖ * discount γ i := by
  rw [state,ContinuousLinearMap.comp_apply,drive_tilt,stateCost, mul_assoc (cost _ _ _ _)]
  exact (bound hγ hρ hC M (drive X F n f) i).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (drive_bound F f) (cost_nonneg hγ hρ hC (norm_nonneg _)))
      (discount_pos _ _).le)

theorem coeff_bound (hγ : 0 < γ) (hρ : γ < ρ) (hC : 0 ≤ C) (f : Source X E n) (i : ℤ) :
    ‖coeff M F R n i (tilt X E (interval n) γ f)‖ ≤
      coeffCost γ ρ C P F R * ‖f‖ * discount γ i := by
  rw [coeff_apply]
  refine (norm_add_le _ _).trans ((add_le_add
    (R.le_opNorm_of_le (state_bound hγ hρ hC f i)) (input_bound f γ i)).trans_eq ?_)
  unfold coeffCost
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Pin
end
