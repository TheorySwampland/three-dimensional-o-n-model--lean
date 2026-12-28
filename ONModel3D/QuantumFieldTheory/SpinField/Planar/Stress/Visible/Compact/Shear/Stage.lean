module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Compact.Shear.Covariance

/-!
# A special conformal motion at the stress origin

A similarity, an inversion and a translation realize the motion.
Its two spatial reflection factors cancel on the stress at the origin.
The remaining weight is exactly the product over the magnetic points.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.WardFlux.Single

open Critical QFTInfra.Foundation QFTInfra.CFT Filter MeasureTheory
open Critical.Interaction hiding radius
open Scaling NonGaussian QFTInfra.Field.CorrelationFunction
open Insertion.Radial Stress.Geometry
open scoped Topology ContDiff RealInnerProductSpace

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M₁ : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K₀ : Kernel 2} {Δ B : ℝ}
    {n : ℕ} {x : Config 2 n} {A : Tensor}

open Chart

variable {t : ℝ} {i : Fin 3}

theorem Covariant.shift (h : Covariant K₀ Δ B) (hA : A.IsSymm) (l : Fin n → Fin 2)
    {u : Point 2} (hd : Function.Injective (Fin.cons u x)) (b : Point 2) :
    Shear.single K₀ Δ B A l (u + b, fun j => x j + b) = Shear.single K₀ Δ B A l (u,x) := by
  simpa only [Matrix.transpose_one, one_mul, mul_one, Matrix.one_mulVec, one_smul,
    Real.one_rpow] using h.similar hA l hd 1 b 1 (by simp) one_pos

theorem stage_injective (ht : t ≠ 0) (i : Fin 3) : Function.Injective (stage i t) := by
  intro a b he
  rw [stage_eq, stage_eq, add_left_inj, smul_right_inj (pow_ne_zero 2 ht)] at he
  have h := congrArg (Stress.reflection (axis i)).transpose.mulVec he
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, reflection_orthogonal (axis_ne i),
    Matrix.one_mulVec, Matrix.one_mulVec] at h
  exact h

theorem stage_tensor (ht : t ≠ 0) (i : Fin 3) (A : Tensor) :
    let Q := Stress.reflection (axis i)
    let U := Stress.reflection (stage i t 0)
    U * (Q * A * Q.transpose) * U.transpose = A := by
  have he : stage i t 0 = t • axis i := by simp [stage_eq]
  have hq := reflection_orthogonal (axis_ne i)
  rw [reflection_symm] at hq
  simp only [he, reflection_scale ht, reflection_symm]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hq, one_mul, Matrix.mul_assoc, hq, mul_one]

theorem stage_weight (ht : t ≠ 0) (hd : ∀ k, 0 < den i t (x k)) (Δ : ℝ) :
    (radius (stage i t 0) ^ 6 * (∏ k, radius (stage i t (x k)) ^ (2*Δ))) *
        (t^2) ^ (-(3+(n:ℝ)*Δ)) = ∏ k, den i t (x k) ^ Δ := by
  have hp := sq_pos_of_ne_zero ht
  have hc : radius (stage i t 0) ^ 6 = (t^2) ^ (3 : ℝ) := by
    rw [Real.rpow_ofNat, ← show 2 * 3 = (6 : ℕ) by norm_num, pow_mul, stage_sq, den_origin,
      mul_one]
  have he (k) : radius (stage i t (x k)) ^ (2*Δ) = (t^2)^Δ * den i t (x k)^Δ := by
    rw [← power_sq, stage_sq, Real.mul_rpow hp.le (hd k).le]
  simp only [he, hc, Finset.prod_mul_distrib, Fin.prod_const]
  rw [← Real.rpow_mul_natCast hp.le, mul_comm Δ (n : ℝ), ← mul_assoc, ← Real.rpow_add hp, Real.rpow_neg hp.le,
    mul_comm _ (∏ k, _), mul_assoc, mul_inv_cancel₀ (Real.rpow_pos_of_pos hp _).ne', mul_one]

theorem Covariant.move_origin (h : Covariant K₀ Δ B) (hA : A.IsSymm)
    (l : Fin n → Fin 2) (hx : Function.Injective (Fin.cons (0 : Point 2) x))
    (hd : ∀ k, 0 < den i t (x k)) :
    Shear.single K₀ Δ B A l (0,move i t ∘ x) =
      (∏ k, den i t (x k)^Δ) * Shear.single K₀ Δ B A l (0,x) := by
  by_cases ht : t = 0
  · subst t
    have h₁ : move i 0 ∘ x = x := funext fun k => move_zero _ _
    simp [h₁, den_zero]
  let Q := Stress.reflection (axis i)
  let y := stage i t ∘ x
  have hy : Function.Injective (Fin.cons (stage i t 0) y) := by
    unfold y
    rw [← Fin.comp_cons]
    exact (stage_injective ht i).comp hx
  have h0 : 0 < den i t 0 := by simp [den_origin]
  have hs := h.similar hA l hx Q (t • axis i) (t^2) (reflection_orthogonal (axis_ne i))
    (sq_pos_of_ne_zero ht)
  have he : (fun k => (t^2) • Q.mulVec (x k) + t • axis i) = y :=
    funext fun k => (stage_eq _ _ _).symm
  rw [he, ← show stage i t 0 = _ from stage_eq i t 0] at hs
  have hq : (Q * A * Q.transpose).IsSymm := polar_symmetric hA
  have hv := h.invert hq l hy (stage_ne ht h0) (fun k => stage_ne ht (hd k))
  rw [stage_tensor ht i A, hs] at hv
  have hi : Function.Injective (Fin.cons (inversion (stage i t 0)) (inversion ∘ y)) := by
    rw [← Fin.comp_cons]
    exact Insertion.Radial.inv_injective.comp hy
  have hw := h.shift hA l hi (-(t⁻¹ • axis i))
  have hm : (fun k => (inversion ∘ y) k + -(t⁻¹ • axis i)) = move i t ∘ x :=
    funext fun k => move_stage ht (hd k)
  rw [hm, move_stage ht h0, Chart.move_origin] at hw
  rw [hw, hv, ← mul_assoc]
  exact congrArg (· * _) (stage_weight ht hd Δ)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.WardFlux.Single
end
