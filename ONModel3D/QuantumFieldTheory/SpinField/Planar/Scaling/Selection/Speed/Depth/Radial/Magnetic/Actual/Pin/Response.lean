module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Pin.Inverse
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The pinned solution is linear in the central value and every
forcing term. Its only residual is a contracted left endpoint. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Pin

open Filter Finset Meet.Green Meet.Resolvent
open Chain.Scale.Report.Gain.Carrier.Recursion

variable {H E X : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {T : H →L[ℝ] H} {P : H →L[ℝ] X} {ρ C : ℝ}
    {M : Mode T (ContinuousLinearMap.id ℝ H) P ρ C} {F : E →L[ℝ] H} {R : H →L[ℝ] E}
    {n : ℕ} {W : ℤ → ℕ → E →L[ℝ] E}
    {γ t : ℝ}

def response (M : Mode T (ContinuousLinearMap.id ℝ H) P ρ C) (F : E →L[ℝ] H)
    (R : H →L[ℝ] E) (W : ℤ → ℕ → E →L[ℝ] E) (n : ℕ) (i : ℤ) :=
  (coeff M F R n i).comp (inverse (adjust M F R W n))

def lifted (M : Mode T (ContinuousLinearMap.id ℝ H) P ρ C) (F : E →L[ℝ] H)
    (R : H →L[ℝ] E) (W : ℤ → ℕ → E →L[ℝ] E) (n : ℕ) (i : ℤ) :=
  (state M F n i).comp (inverse (adjust M F R W n))

theorem power_bound {B : H →L[ℝ] H} (ht : ‖B‖ ≤ t) (k : ℕ) (x : H) :
    ‖(B ^ k) x‖ ≤ t ^ k * ‖x‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',pow_succ' t]
    change ‖B ((B ^ k) x)‖ ≤ _
    exact (B.le_of_opNorm_le ht _).trans ((mul_le_mul_of_nonneg_left ih
      ((norm_nonneg _).trans ht)).trans_eq (mul_assoc _ _ _).symm)

variable [CompleteSpace E] [CompleteSpace X]

theorem lifted_bound (hγ : 0 < γ) (hρ : γ < ρ) (hC : 0 ≤ C)
    (hn : ‖1 - conjugate γ (adjust M F R W n)‖ ≤ 1/2) (f : Source X E n) (i : ℤ) :
    ‖lifted M F R W n i f‖ ≤
      2 * stateCost γ ρ C P F * ‖tilt X E (interval n) (-γ) f‖ * discount γ i := by
  have ht := state_bound (M := M) (F := F) hγ hρ hC
    (tilt X E (interval n) (-γ) (inverse (adjust M F R W n) f)) i
  rw [tilt_reverse] at ht
  refine ht.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (inverse_bound hn f) (stateCost_nonneg hγ hρ hC)) (discount_pos _ _).le).trans_eq ?_)
  ring

theorem response_bound (hγ : 0 < γ) (hρ : γ < ρ) (hC : 0 ≤ C)
    (hn : ‖1 - conjugate γ (adjust M F R W n)‖ ≤ 1/2) (f : Source X E n) (i : ℤ) :
    ‖response M F R W n i f‖ ≤
      2 * coeffCost γ ρ C P F R * ‖tilt X E (interval n) (-γ) f‖ * discount γ i := by
  have ht := coeff_bound (M := M) (F := F) (R := R) hγ hρ hC
    (tilt X E (interval n) (-γ) (inverse (adjust M F R W n) f)) i
  rw [tilt_reverse] at ht
  refine ht.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (inverse_bound hn f) (coeffCost_pos hγ hρ hC).le) (discount_pos _ _).le).trans_eq ?_)
  ring

theorem lifted_center (h : Right M)
    (hn : ‖1 - conjugate γ (adjust M F R W n)‖ ≤ 1/2) (f : Source X E n) :
    P (lifted M F R W n 0 f) = f.1 :=
  by
    have he := congrArg Prod.fst (inverse_eq hn f)
    exact (center h F (inverse (adjust M F R W n) f)).trans he

theorem defect (h : Right M) (hn : ‖1 - conjugate γ (adjust M F R W n)‖ ≤ 1/2)
    (f : Source X E n) {j : ℤ} (hj : j ∈ interval n) :
    response M F R W n j f -
      (∑ k ∈ range (j+n).toNat, W j k (response M F R W n (j-1-k) f)) - input X E n j f =
      R ((remainder T F R ^ (j+n).toNat) (lifted M F R W n (-(n:ℤ)) f)) := by
  have he := recurrence h F R W (inverse (adjust M F R W n) f) ⟨j,hj⟩
  rw [inverse_eq hn] at he
  rw [input_mem f hj]
  exact sub_eq_iff_eq_add.mpr (he.trans (add_comm _ _))

theorem defect_bound (h : Right M) (hγ : 0 < γ) (hρ : γ < ρ) (hC : 0 ≤ C)
    (ht : ‖remainder T F R‖ ≤ t)
    (hn : ‖1 - conjugate γ (adjust M F R W n)‖ ≤ 1/2) (f : Source X E n)
    {j : ℤ} (hj : j ∈ interval n) :
    ‖response M F R W n j f -
      (∑ k ∈ range (j+n).toNat, W j k (response M F R W n (j-1-k) f)) - input X E n j f‖ ≤
      2 * coeffCost γ ρ C P F R * ‖tilt X E (interval n) (-γ) f‖ *
        discount γ (-(n:ℤ)) * t ^ (j+n).toNat := by
  rw [defect h hn f hj]
  have ht₀ := (norm_nonneg _).trans ht
  refine (R.le_opNorm_of_le ((power_bound ht _ _).trans
    (mul_le_mul_of_nonneg_left (lifted_bound hγ hρ hC hn f _) (pow_nonneg ht₀ _)))).trans ?_
  unfold coeffCost
  rw [show (2:ℝ) * (‖R‖ * stateCost γ ρ C P F + 1) =
    2 * (‖R‖ * stateCost γ ρ C P F) + 2 by ring,add_mul,add_mul,add_mul]
  refine le_trans (le_of_eq ?_) (le_add_of_nonneg_right
    (mul_nonneg (mul_nonneg (by positivity) (discount_pos _ _).le) (pow_nonneg ht₀ _)))
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Pin
end
