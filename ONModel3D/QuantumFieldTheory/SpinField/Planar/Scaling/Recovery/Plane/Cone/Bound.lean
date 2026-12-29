module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Cone.Diagonal
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! Passing from a diagonal displacement to a pure spatial displacement
by a positive two-step transfer. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Cone

open Filter MeasureTheory StatisticalMechanics
open NonGaussian (betaChi)
open Scaling.Equator.Loop.Time
open Light.Plane (Whole forward)
open scoped ComplexInnerProductSpace

private theorem lower {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {T : E →L[ℂ] E} (ht : T.IsPositive) (x : E) : ‖x‖ ≤ ‖(1+T) x‖ := by
  rcases (norm_nonneg x).eq_or_lt with h|h
  · rw [← h]
    exact norm_nonneg _
  apply le_of_mul_le_mul_left _ h
  refine le_trans ?_ (re_inner_le_norm (𝕜 := ℂ) x ((1+T) x))
  rw [add_apply,one_apply_eq_self,inner_add_right,
    map_add,inner_self_eq_norm_sq,← sq]
  exact le_add_of_nonneg_right (ht.re_inner_nonneg_right x)

private theorem identity {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {A W : E →L[ℂ] E} (ha : IsSelfAdjoint A)
    (hw : W * star W = 1) (hc : Commute A W) (n : ℕ) :
    let D := (1-A^2*W)*A^n
    (1+A^2)*((1-W)*A^n) = D - W * star D := by
  intro D
  have hstar : star D = A^n - A^n * star W * A^2 := by
    simp only [D,star_mul,star_sub,star_one,star_pow,ha.star_eq]
    noncomm_ring
  have hterm : W * (A^n * star W * A^2) = A^2 * A^n := by
    rw [← mul_assoc,← mul_assoc, (hc.symm.pow_right n).eq, mul_assoc (A^n), hw,
      mul_one, ((Commute.refl A).pow_pow n 2).eq]
  rw [hstar,mul_sub W,hterm]
  dsimp only [D]
  noncomm_ring

private theorem remove {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {A V : E →L[ℂ] E} (ha : IsSelfAdjoint A)
    (hp : (A^2).IsPositive) (hv : ‖V^2‖ ≤ 1)
    (hl : star V * V = 1) (hr : V * star V = 1) (hc : Commute A V) (n : ℕ) :
    ‖(1-V^2)*A^n‖ ≤ 2 * ‖(1-A^2*V^2)*A^n‖ := by
  let D := (1-A^2*V^2)*A^n
  let X := (1-V^2)*A^n
  have hV : Commute V (star V) := hr.trans hl.symm
  have hw : V^2 * star (V^2) = 1 := by rw [star_pow,← hV.mul_pow,hr,one_pow]
  have he : (1+A^2)*X = D - V^2 * star D := identity ha hw (hc.pow_right 2) n
  calc
    ‖X‖ ≤ ‖(1+A^2)*X‖ :=
      ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x =>
        (lower hp (X x)).trans (((1+A^2)*X).le_opNorm x)
    _ = ‖D - V^2 * star D‖ := congrArg norm he
    _ ≤ ‖D‖ + ‖V^2 * star D‖ := norm_sub_le D (V^2 * star D)
    _ ≤ ‖D‖ + ‖D‖ := add_le_add le_rfl ((norm_mul_le _ _).trans
      ((mul_le_of_le_one_left (norm_nonneg (star D)) hv).trans_eq (norm_star D)))
    _ = _ := (two_mul _).symm

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} (hν : IsFreeBoundaryState betaChi ν)

theorem U_norm (i : Fin 2) : ‖U hν i‖ ≤ 1 :=
  spatial_opNorm_le hν _ (transverse_plane i 1)

theorem U_sq_norm (i : Fin 2) : ‖U hν i ^ 2‖ ≤ 1 := by
  rw [U_sq]
  exact spatial_opNorm_le _ _ _

/-- One horizontal displacement of two sites, after sixteen lattice
time steps per unit of smoothing. -/
theorem bound (i : Fin 2) (L : ℕ) (hL : 0 < L) :
    ‖(1 - U hν i ^ 2) * (forward hν)^(2*(8*L))‖ ≤ 8192 / ((L:ℝ)+1) := by
  have hp : ((forward hν)^2).IsPositive := by
    rw [pow_two]
    exact Light.Plane.step_positive hν
  refine (remove (forward_self hν) hp (U_sq_norm hν i)
    (unitary_left hν i) (unitary_right hν i) (forward_commute hν i) _).trans ?_
  rw [show (8192:ℝ) = 2 * 4096 by norm_num,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (diagonal hν i L hL) (by norm_num)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Cone
end
