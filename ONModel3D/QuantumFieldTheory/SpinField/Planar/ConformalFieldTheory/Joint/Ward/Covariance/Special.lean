module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint.Ward.Label
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Special.Covariance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Chart

/-! # Special conformal motions of a primary family

A mirror, a translation and an inversion compose to the special conformal
motion along an axis. The primary law under this motion follows for
currents and stress tensors at all positions together. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint

open Critical.Interaction hiding radius
open Critical QFTInfra.CFT QFTInfra.Foundation QFTInfra.Field.CorrelationFunction
open Filter MeasureTheory
open scoped Topology ContDiff

open Stress.Geometry Matrix
open Stress.WardFlux.Chart

variable {G : Mixed} {Δ t : ℝ} {j : Fin 3} {n : ℕ} {x : Config 2 n}

/-- The weights Δ, two and three of the three species. -/
abbrev weight (Δ : ℝ) : Label → ℝ := CurrentStressKernel.dimension fun _ => Δ

theorem weight_transform (Δ : ℝ) (Q : Frame 2) (m : Label) :
    weight Δ (CurrentStressKernel.transform Q m) = weight Δ m := by
  rcases m with (s | v) | A <;> rfl

theorem transform_mul (Q R : Frame 2) (m : Label) :
    CurrentStressKernel.transform Q (CurrentStressKernel.transform R m) =
      CurrentStressKernel.transform (Q * R) m := by
  rcases m with (s | ⟨c, v⟩) | A
  · rfl
  · change (.inl (.inr (c, Q.mulVec (R.mulVec v))) : Label) = .inl (.inr (c, (Q * R).mulVec v))
    rw [Matrix.mulVec_mulVec]
  · change (.inr (Q * (R * A * R.transpose) * Q.transpose) : Label) =
      .inr (Q * R * A * (Q * R).transpose)
    simp only [Matrix.transpose_mul, Matrix.mul_assoc]

theorem transform_one (m : Label) : CurrentStressKernel.transform (1 : Frame 2) m = m := by
  rcases m with (s | ⟨c, v⟩) | A
  · rfl
  · change (.inl (.inr (c, (1 : Frame 2).mulVec v)) : Label) = .inl (.inr (c, v))
    rw [Matrix.one_mulVec]
  · change (.inr (1 * A * (1 : Frame 2).transpose) : Label) = .inr A
    rw [Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]

private theorem stage_injective (j : Fin 3) (ht : t ≠ 0) :
    Function.Injective (stage j t) := by
  intro a b h
  rw [stage_eq, stage_eq, add_left_inj, smul_right_inj (pow_ne_zero 2 ht)] at h
  have he := congrArg (Stress.reflection (axis (d := 2) j)).transpose.mulVec h
  rw [mulVec_mulVec, mulVec_mulVec, reflection_orthogonal (axis_ne j), one_mulVec, one_mulVec] at he
  exact he

private theorem cancel_power (ht : t ≠ 0) (hd : ∀ k, 0 < den j t (x k)) (d : Fin n → ℝ) :
    (∏ k, radius (stage j t (x k)) ^ (2 * d k)) * (t ^ 2) ^ (-(∑ k, d k)) =
      ∏ k, den j t (x k) ^ d k := by
  have hp : 0 < t ^ 2 := sq_pos_of_ne_zero ht
  rw [Real.rpow_neg hp.le, Real.rpow_sum_of_pos hp,
    ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [← power_sq, stage_sq, Real.mul_rpow hp.le (hd k).le, mul_comm _ (den _ _ _ ^ _),
    mul_assoc, mul_inv_cancel₀ (Real.rpow_pos_of_pos hp _).ne', mul_one]

theorem special_primary (hc : PrimaryCovariance G (weight Δ) CurrentStressKernel.transform)
    (l : Fin n → Label) (hx : Function.Injective x) (hd : ∀ k, 0 < den j t (x k)) :
    G n (fun k => CurrentStressKernel.transform (rotor j t (x k)) (l k)) (fun k => move j t (x k)) =
      (∏ k, den j t (x k) ^ weight Δ (l k)) * G n l x := by
  by_cases ht : t = 0
  · subst t
    simp only [move_zero, rotor_zero, transform_one, den_zero, Real.one_rpow,
      Finset.prod_const_one, one_mul]
  let Q : Frame 2 := Stress.reflection (axis (d := 2) j)
  let y : Config 2 n := fun k => stage j t (x k)
  have hy : Function.Injective y := (stage_injective j ht).comp hx
  have hp (k : Fin n) : y k ≠ 0 := stage_ne ht (hd k)
  have hs := hc.similarity n l x hx Q (t • axis j) (t ^ 2)
    (reflection_orthogonal (axis_ne j)) (sq_pos_of_ne_zero ht)
  have he : (fun k => (t ^ 2) • Q.mulVec (x k) + t • axis j) = y :=
    funext fun k => (stage_eq _ _ _).symm
  rw [he] at hs
  have hi := hc.inversion n (CurrentStressKernel.transform Q ∘ l) y hy hp
  have hl : (fun k => CurrentStressKernel.transform (reflection (y k))
      ((CurrentStressKernel.transform Q ∘ l) k)) =
      fun k => CurrentStressKernel.transform (rotor j t (x k)) (l k) := by
    have hr (u : Point 2) : reflection u = Stress.reflection u := rfl
    funext k
    simp only [y, Function.comp_apply, stage, hr, reflection_scale ht, transform_mul, Q, rotor]
  have hw : (∏ k, radius (y k) ^ (2 * weight Δ ((CurrentStressKernel.transform Q ∘ l) k))) =
      ∏ k, radius (stage j t (x k)) ^ (2 * weight Δ (l k)) :=
    Finset.prod_congr rfl fun k _ => by rw [Function.comp_apply, weight_transform]
  rw [hl, hw, hs, ← mul_assoc, cancel_power ht hd] at hi
  have hv := hc.similarity n (fun k => CurrentStressKernel.transform (rotor j t (x k)) (l k))
    (inversion ∘ y) (Stress.Insertion.Radial.inv_injective.comp hy) 1 (-(t⁻¹ • axis j)) 1
    (by simp) one_pos
  have hm : (fun k => (1:ℝ) • (1 : Frame 2).mulVec ((inversion ∘ y) k) + -(t⁻¹ • axis j)) =
      fun k => move j t (x k) := by
    funext k
    rw [one_mulVec, one_smul]
    exact move_stage ht (hd k)
  have ho (q : Fin n → Label) : CurrentStressKernel.transform (1 : Frame 2) ∘ q = q :=
    funext fun k => transform_one (q k)
  rw [hm, ho, Real.one_rpow, one_mul] at hv
  exact hv.trans hi

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint
end
