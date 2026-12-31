module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Density.Polynomial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Refine.Moment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Stability of the finite record moments under products, finite sums
and reciprocal series at unit constant coefficient. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Density

open Finset
open Meet.Reading.Orbit renaming weight → stageWeight
open WordJet (Direction testNorm)
open scoped Classical

variable {I : Type*} {N : I → ℕ} {X : I → Type} [∀ i, Fintype (X i)]
    {w : ∀ i, X i → ℝ}
open PowerSeries

namespace Moments
variable {f g : ∀ i, X i → ℝ} (hw : ∀ i x, 0 ≤ w i x) (h₁ : ∀ i, ∑ x, w i x = 1)

include h₁ in
theorem constant (c : ℝ) : Moments N w (fun _ _ => c) := by
  intro p
  simp only [← sum_mul,h₁,one_mul]
  exact Polynomial.constant (by positivity)

include hw in
theorem plus (h : Moments N w f) (h' : Moments N w g) : Moments N w (fun i x => f i x + g i x) :=
  (h.add hw h').mono hw fun _ _ =>
    (abs_add_le ..).trans (le_abs_self _)

include hw h₁ in
theorem sum {J : Type*} {s : Finset J} {F : J → ∀ i, X i → ℝ}
    (h : ∀ j ∈ s, Moments N w (F j)) :
    Moments N w (fun i x => ∑ j ∈ s, F j i x) := by
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty]; exact constant h₁ _
  | @insert j s hj ih =>
    simp only [sum_insert hj]
    exact (h j (mem_insert_self ..)).plus hw (ih fun i hi => h i (mem_insert_of_mem hi))

theorem pow (h : Moments N w f) (p : ℕ) : Moments N w (fun i x => f i x ^ p) := by
  intro n
  simpa only [abs_pow,pow_mul] using h (p*n)

include hw h₁ in
theorem series {M : ℕ} {U : ∀ i, X i → Direction}
    (h : ∀ k ≤ M, Moments N w (fun i x => coeff k (U i x))) :
    Moments N w (fun i x => testNorm M 1 (U i x)) := by
  simp only [WordJet.testNorm,WordJet.radius_eq,WordJet.realNorm_eq,abs_one,one_pow,mul_one]
  refine sum hw h₁ fun j hj => ?_
  exact (h j (Nat.le_of_lt_succ (mem_range.mp hj))).mono hw fun _ _ => (abs_abs _).le

end Moments

theorem inverse_bound (M : ℕ) (U : Direction) (h : constantCoeff U = 1) :
    testNorm M 1 U⁻¹ ≤ (2 * (1 + testNorm M 1 U))^M * 2 := by
  let A := 2 * (1 + testNorm M 1 U)
  have hA : 1 ≤ A := one_le_mul_of_one_le_of_one_le one_le_two
    (le_add_of_nonneg_right (apply_nonneg ..))
  have hp := zero_lt_one.trans_le hA
  have hu := inv_le_one_of_one_le₀ hA
  let P := testNorm M A⁻¹
  have hx : P (U-1) ≤ 1/2 := by
    have ht := WordJet.test_positive (inv_nonneg.mpr hp.le) hu M U
    rw [coeff_zero_eq_constantCoeff_apply,h,map_one] at ht
    refine ht.trans ?_
    rw [inv_mul_le_iff₀ hp]
    dsimp [A]
    linarith
  have hy : P U⁻¹ ≤ 2 := by
    have hm := (map_mul_le_mul P (U-1) U⁻¹).trans
      (mul_le_mul_of_nonneg_right hx (apply_nonneg ..))
    rw [sub_mul,PowerSeries.mul_inv_cancel _ (by rw [h]; exact one_ne_zero),one_mul] at hm
    have hh := WordJet.sub_add_bound P U⁻¹ 1
    rw [← neg_sub,map_neg_eq_map,show P 1 = 1 from WordJet.test_one ..] at hh
    linarith only [hm,hh]
  have hv := WordJet.Refine.recover_radius (inv_pos.mpr hp) hu M U⁻¹
  rw [inv_inv] at hv
  exact hv.trans (mul_le_mul_of_nonneg_left hy (pow_nonneg hp.le _))

theorem Moments.inverse (hw : ∀ i x, 0 ≤ w i x) (h₁ : ∀ i, ∑ x, w i x = 1)
    {M : ℕ} {U : ∀ i, X i → Direction}
    (h : Moments N w (fun i x => testNorm M 1 (U i x)))
    (hu : ∀ i x, constantCoeff (U i x) = 1) :
    Moments N w (fun i x => testNorm M 1 (U i x)⁻¹) := by
  have h₂ : Moments N w (fun _ _ => (2:ℝ)) := Moments.constant h₁ 2
  have h₃ := h₂.mul hw ((Moments.constant h₁ 1).plus hw h)
  refine ((h₃.pow M).mul hw h₂).mono hw fun i x => ?_
  rw [abs_of_nonneg (apply_nonneg ..)]
  exact (inverse_bound M _ (hu i x)).trans (le_abs_self _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Density
end
