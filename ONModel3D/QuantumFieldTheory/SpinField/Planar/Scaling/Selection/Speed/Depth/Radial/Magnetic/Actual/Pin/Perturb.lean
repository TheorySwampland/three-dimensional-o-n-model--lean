module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Pin.Delay
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Pin.History
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Pin.Bound
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The moving delay table acts as a small perturbation of the
identity on the source data with its exponential discount. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Pin

open Finset Meet.Green Meet.Resolvent

variable {H E X : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {T : H →L[ℝ] H} {P : H →L[ℝ] X} {ρ C : ℝ}
    {M : Mode T (ContinuousLinearMap.id ℝ H) P ρ C} {F : E →L[ℝ] H} {R : H →L[ℝ] E}
    {n : ℕ} {W : ℤ → ℕ → E →L[ℝ] E}
    {γ δ ε : ℝ}

theorem deviation (hγ : 0 < γ) (hρ : γ < ρ) (hC : 0 ≤ C)
    (hc : Close n (kernel T F R) W γ δ) (f : Source X E n) (j : ↥(interval n)) :
    let g := tilt X E (interval n) γ f
    ‖g.2 j - (adjust M F R W n g).2 j‖ ≤
      δ * coeffCost γ ρ C P F R * ‖f‖ * discount γ j.val := by
  intro g
  rw [adjust_apply,sub_add_cancel_left, norm_neg]
  have hp := coeffCost_pos (P := P) (F := F) (R := R) hγ hρ hC
  have hn := discount_pos γ j.val
  refine (norm_sum_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (hc j.val j.property) hp.le) (norm_nonneg f)) hn.le))
  rw [sum_mul,sum_mul,sum_mul]
  refine sum_le_sum fun k _ => ?_
  refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
  have he := (coeff_bound (M := M) (F := F) (R := R) hγ hρ hC f (j.val-1-k)).trans
    (mul_le_mul_of_nonneg_left (relative hγ.le _ _) (by positivity))
  exact (mul_le_mul_of_nonneg_left he (norm_nonneg _)).trans_eq (by ring)

def conjugate (γ : ℝ) (A : Source X E n →L[ℝ] Source X E n) :=
  (tilt X E (interval n) (-γ)).comp (A.comp (tilt X E (interval n) γ))

theorem conjugate_bound (A : Source X E n →L[ℝ] Source X E n)
    (hε : 0 ≤ ε) (h₀ : ∀ f, (A f).1 = f.1)
    (he : ∀ f : Source X E n, ∀ j : ↥(interval n),
      let g := tilt X E (interval n) γ f
      ‖g.2 j - (A g).2 j‖ ≤ ε * ‖f‖ * discount γ j.val) :
    ‖1 - conjugate γ A‖ ≤ ε := by
  apply ContinuousLinearMap.opNorm_le_bound _ hε
  intro f
  let g := tilt X E (interval n) γ f
  have hid : (1 - conjugate γ A) f = tilt X E (interval n) (-γ) (g - A g) := by
    rw [map_sub,show tilt X E (interval n) (-γ) g = f from tilt_cancel _ _]
    rfl
  rw [hid,Prod.norm_def]
  refine max_le ?_ ((pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j => ?_)
  · change ‖g.1 - (A g).1‖ ≤ _
    rw [h₀,sub_self,norm_zero]
    positivity
  change ‖discount (-γ) j.val • (g.2 j - (A g).2 j)‖ ≤ _
  rw [norm_smul_of_nonneg (discount_pos _ _).le,discount,neg_mul,Real.exp_neg,
    inv_mul_le_iff₀ (Real.exp_pos _),mul_comm (Real.exp _)]
  exact he f j

theorem near (hγ : 0 < γ) (hρ : γ < ρ) (hC : 0 ≤ C) (hδ : 0 ≤ δ)
    (hc : Close n (kernel T F R) W γ δ) :
    ‖1 - conjugate γ (adjust M F R W n)‖ ≤ δ * coeffCost γ ρ C P F R :=
  conjugate_bound _ (mul_nonneg hδ (coeffCost_pos hγ hρ hC).le)
    (fun _ => rfl) (deviation hγ hρ hC hc)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Pin
end
