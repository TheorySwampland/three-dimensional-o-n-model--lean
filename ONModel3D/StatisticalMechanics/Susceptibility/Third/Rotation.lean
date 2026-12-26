module

public import ONModel3D.StatisticalMechanics.Susceptibility.Third.Pair

/-! Charge balance in the real field. Rotating the imaginary part of a
same-sign product gives twice its real part, producing the correction term
in thermal.md (6). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Third

open LeeYang
open LayerBridge.Capacity (Changes variation hasDerivAt_turn_coord mean_const_mul)
open ExternalField.Decay (generator_apply mean_combine continuous_coord)
open Probe (charge_pair continuous_action changes_action ward)

variable {N : ℕ+} {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
  {D : ℝ} (A : Frame N V E D)

omit [Fintype V] in
theorem changes_Q (x y : V) :
    Changes A.j A.i (fun _ => 1) (Q A x y) (fun σ => -2 * P A x y σ) := by
  intro t σ
  have h (z : V) (a : Fin N) := hasDerivAt_turn_coord A.j A.i a (fun _ => 1) t σ z
  refine (((h x A.i).fun_mul (h y A.j)).fun_add ((h x A.j).fun_mul (h y A.i))).congr_deriv ?_
  simp only [generator_apply A.ij.symm, ite_true, ite_eq_right A.ij.symm, P, charge_pair]
  ring

theorem balance (f : V → ℝ) (x y : V) :
    mean (A.action f) (fun σ => Q A x y σ * projection f A.j σ) =
      2 * mean (A.action f) (P A x y) := by
  have h := variation (continuous_action A f) (continuous_projection f A.j)
    (continuous_Q A x y) ((continuous_P A x y).const_mul (-2))
    (changes_action A f) (changes_Q A x y)
  rw [mean_const_mul] at h
  linarith only [h]

theorem balance_sum (f : V → ℝ) (x y : V) :
    (∑ z, f z * mean (A.action f) (fun σ => Q A x y σ * (σ z).val A.j)) =
      2 * mean (A.action f) (P A x y) := by
  let F (z : V) (σ : V → Spin N) := Q A x y σ * (σ z).val A.j
  have hF (z : V) : Continuous (F z) := (continuous_Q A x y).mul (continuous_coord z A.j)
  have h := mean_combine (continuous_action A f) f (fun _ => 0) F F hF hF
  simp only [zero_mul, add_zero] at h
  rw [← balance]
  refine h.symm.trans (congrArg _ (funext fun σ => ?_))
  rw [projection, Finset.mul_sum]
  exact Finset.sum_congr rfl fun z _ => mul_left_comm _ _ _

def correction (f : V → ℝ) (x y z : V) :=
  mean (A.action f) (fun σ => Q A x y σ * (σ z).val A.j) -
    A.m f x * A.T f y z - A.m f y * A.T f x z

theorem correction_sum (f : V → ℝ) (x y : V) :
    (∑ z, f z * correction A f x y z) = -2 * A.defect f x y := by
  have h (a b : V) : (∑ z, f z * (A.m f a * A.T f b z)) = A.m f a * A.m f b := by
    rw [ward A f b, Finset.mul_sum]
    exact Finset.sum_congr rfl fun z _ => mul_left_comm _ _ _
  simp only [correction, mul_sub, Finset.sum_sub_distrib, h, balance_sum]
  rw [defect_eq]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Third
end
