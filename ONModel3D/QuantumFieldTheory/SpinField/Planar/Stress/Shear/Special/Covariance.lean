module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Special.Exterior
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Chart

/-! The primary law under a finite axial special conformal motion,
including the case of a scalar insertion at its fixed point. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation QFTInfra.CFT
open Filter Stress.Geometry Matrix Insertion
open scoped Topology ContDiff

namespace WardFlux
namespace Chart

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ t : ℝ} {u : Point 2} {j : Fin 3}
    {n : ℕ} {x : Config 2 n}

open ScalarStressKernel
open Fixed.Construction.Mirror (transform_mul transform_one dimension_transform)

private theorem stage_injective (j : Fin 3) (ht : t ≠ 0) :
    Function.Injective (stage j t) := by
  intro a b h
  rw [stage_eq, stage_eq, add_left_inj, smul_right_inj (pow_ne_zero 2 ht)] at h
  have he := congrArg (reflection (axis (d := 2) j)).transpose.mulVec h
  rw [mulVec_mulVec, mulVec_mulVec, reflection_orthogonal (axis_ne j), one_mulVec, one_mulVec] at he
  exact he

private theorem shift (hc : G.IsPrimary (fun _ => Δ)) (l : Fin n → Fin 2 ⊕ Tensor)
    (hx : Function.Injective x) (v : Point 2) :
    G n l (fun k => x k + v) = G n l x := by
  have h := (hc n l x hx).1 1 v 1 (by simp) one_pos
  have h₁ : transform 1 ∘ l = l := funext fun i => transform_one (l i)
  simpa only [h₁, one_mulVec, one_smul, Real.one_rpow, one_mul] using h

private theorem cancel_power (ht : t ≠ 0) (hd : ∀ k, 0 < den j t (x k)) (d : Fin n → ℝ) :
    (∏ k, radius (stage j t (x k)) ^ (2 * d k)) * (t ^ 2) ^ (-(∑ k, d k)) =
      ∏ k, den j t (x k) ^ d k := by
  have hp : 0 < t ^ 2 := sq_pos_of_ne_zero ht
  rw [Real.rpow_neg hp.le, Real.rpow_sum_of_pos hp,
    ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [← power_sq, stage_sq, Real.mul_rpow hp.le (hd k).le, mul_comm _ (den _ _ _ ^ _),
    mul_assoc, mul_inv_cancel₀ (Real.rpow_pos_of_pos hp _).ne', mul_one]

theorem primary_of_primary (hc : G.IsPrimary (fun _ => Δ)) (l : Fin n → Fin 2 ⊕ Tensor)
    (hx : Function.Injective x) (hd : ∀ k, 0 < den j t (x k)) :
    G n (fun k => transform (rotor j t (x k)) (l k)) (move j t ∘ x) =
      (∏ k, den j t (x k) ^ dimension (fun _ => Δ) (l k)) * G n l x := by
  by_cases ht : t = 0
  · subst t
    have he : move j 0 ∘ x = x := funext fun k => move_zero _ _
    simp only [he, rotor_zero, transform_one, den_zero, Real.one_rpow, Finset.prod_const_one,
      one_mul]
  let Q := reflection (axis (d := 2) j)
  let y := stage j t ∘ x
  have hy : Function.Injective y := (stage_injective j ht).comp hx
  have hp (k : Fin n) : y k ≠ 0 := stage_ne ht (hd k)
  have hs := (hc n l x hx).1 Q (t • axis j) (t ^ 2)
    (reflection_orthogonal (axis_ne j)) (sq_pos_of_ne_zero ht)
  have he : (fun k => (t ^ 2) • Q.mulVec (x k) + t • axis j) = y :=
    funext fun k => (stage_eq _ _ _).symm
  rw [he] at hs
  have hi := (hc n (transform Q ∘ l) y hy).2 hp
  have hl : (fun k => transform (reflection (y k)) ((transform Q ∘ l) k)) =
      (fun k => transform (rotor j t (x k)) (l k)) := by
    funext k
    simp only [y, Function.comp_apply, stage, reflection_scale ht, transform_mul, Q, rotor]

  have hw : (∏ k, radius (y k) ^ (2 * dimension (fun _ => Δ) ((transform Q ∘ l) k))) =
      ∏ k, radius (stage j t (x k)) ^ (2 * dimension (fun _ => Δ) (l k)) := by
    simp only [y, Function.comp_apply, dimension_transform]
  have hm : move j t ∘ x = fun k => (inversion ∘ y) k + -(t⁻¹ • axis j) :=
    funext fun k => (move_stage ht (hd k)).symm
  erw [hl, hw, hs, ← mul_assoc, cancel_power ht hd] at hi
  rw [hm, shift hc _ (Radial.inv_injective.comp hy)]
  exact hi

theorem primary (hc : G.IsConformal (fun _ => Δ)) (l : Fin n → Fin 2 ⊕ Tensor)
    (hx : Function.Injective x) (hd : ∀ k, 0 < den j t (x k)) :
    G n (fun k => transform (rotor j t (x k)) (l k)) (move j t ∘ x) =
      (∏ k, den j t (x k) ^ dimension (fun _ => Δ) (l k)) * G n l x :=
  primary_of_primary hc.primary l hx hd

end Chart
end WardFlux

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
