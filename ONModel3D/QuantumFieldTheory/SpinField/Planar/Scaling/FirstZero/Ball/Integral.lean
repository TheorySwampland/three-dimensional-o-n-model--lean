module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Ball.Map
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Length
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! Change of variables for a configuration of inverted windows. The
windows vanish on the excluded coordinate planes, so values of the
kernel there never enter the identity. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Ball

open Critical Critical.Interaction Collision Filter MeasureTheory QFTInfra.Foundation
open UniqueCFT.Kelvin (Good positions differential positions_twice)

variable {T : RealTest →ₗ[ℝ] RealTest} {δ : ℝ} {n : ℕ}

theorem weight_cancel (δ : ℝ) {x : Config 2 n} (hx : Away x) :
    weight (-δ) x * weight δ x = 1 := by
  rw [weight, weight, ← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun i _ => ?_
  rw [← Real.rpow_add (radius_pos (hx i)), mul_neg, neg_add_cancel, Real.rpow_zero]

private theorem restrict (G : Config 2 n → ℝ) {f : Fin n → RealTest} (hf : ∀ i, Good (f i)) :
    integrate G f = ∫ x in {x | Away x}, G x * ∏ i, f i (x i) := by
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  by_contra hn
  apply hx
  intro i
  exact (hf i).nonzero (subset_tsupport _ (Finset.prod_ne_zero_iff.mp
    (right_ne_zero_of_mul hn) i (Finset.mem_univ _)))

private theorem measurable (n : ℕ) : MeasurableSet {x : Config 2 n | Away x} := by
  unfold Away
  rw [Set.ofPred_forall]
  exact (isOpen_iInter_of_finite fun i =>
    isOpen_ne_fun (continuous_apply i) continuous_const).measurableSet

theorem integrate_congr {G H : Config 2 n → ℝ} {f : Fin n → RealTest} (hf : ∀ i, Good (f i))
    (h : ∀ x, Away x → G x = H x) : integrate G f = integrate H f := by
  rw [restrict G hf, restrict H hf]
  exact setIntegral_congr_fun (measurable n) fun x hx => congrArg (· * _) (h x hx)

private theorem image (n : ℕ) :
    positions '' {x : Config 2 n | Away x} = {x | Away x} := by
  have hm {x : Config 2 n} (hx : Away x) : Away (positions x) :=
    fun i h => hx i (UniqueCFT.Kelvin.inv_eq_zero.mp h)
  exact Set.Subset.antisymm (Set.image_subset_iff.mpr fun _ hx => hm hx)
    (fun x hx => ⟨positions x, hm hx, positions_twice x⟩)

private theorem factor (δ : ℝ) {x : Point 2} (hx : x ≠ 0) :
    radius x ^ (2 * δ - 6) =
      (radius x ^ 2)⁻¹ ^ 3 * radius (UniqueCFT.Kelvin.inv x) ^ (2 * -δ) := by
  have hr : radius (UniqueCFT.Kelvin.inv x) = (radius x)⁻¹ := UniqueCFT.Kelvin.radius_inv hx
  rw [hr, mul_neg, ← Real.rpow_neg_eq_inv_rpow, neg_neg,
    Real.rpow_sub (radius_pos hx), inv_pow, ← pow_mul]
  norm_num [div_eq_mul_inv, mul_comm]

theorem Acts.integrate_pull (ht : Acts δ T) {n : ℕ} (G : Config 2 n → ℝ) (f : Fin n → RealTest)
    (hf : ∀ i, Good (f i)) : integrate G (T ∘ f) = integrate (pull δ G) f := by
  let : Measure.IsAddHaarMeasure (volume : Measure (Config 2 n)) :=
    Measure.pi.isAddHaarMeasure (fun _ : Fin n => (volume : Measure (Point 2)))
  have hg : ∀ i, Good ((T ∘ f) i) := fun i => ht.good (hf i)
  have hi := (show Function.Involutive (@positions n) from positions_twice).injective
  have he := integral_image_eq_integral_abs_det_fderiv_smul volume (measurable n)
    (f' := differential) (fun _ hx => (UniqueCFT.Kelvin.hasFDerivAt_positions hx).hasFDerivWithinAt)
    hi.injOn (fun x => pull δ G x * ∏ i, f i (x i))
  rw [image n] at he
  rw [restrict G hg, restrict _ hf, he]
  refine setIntegral_congr_fun (measurable n) fun x hx => ?_
  have h : (∏ i, (T ∘ f) i (x i)) =
      |(differential x).det| * weight (-δ) (positions x) * ∏ i, f i (positions x i) := by
    rw [UniqueCFT.Kelvin.abs_det_positions hx, weight, ← Finset.prod_mul_distrib,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Function.comp_apply, ht _ (hf i), factor δ (hx i)]
    rfl
  rw [h, pull, positions_twice, smul_eq_mul]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Ball
