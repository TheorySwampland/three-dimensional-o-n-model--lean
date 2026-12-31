module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Finite

/-! The unnormalized Ginibre covariance has a nonnegative series when
a set of positive couplings varies together. Expand only the local
perturbation. The remaining graph supplies a positive Gram form. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Enhance

open PhaseDiagram PhaseDiagram.XY DotKernel ReflectionKernel
open QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat

section Kernel

variable {X I J : Type} [TopologicalSpace X] [CompactSpace X] [Fintype I] [Fintype J]

/-- The fixed interaction is kept at full strength at each order of
the local expansion. -/
private theorem positive_term (a : I → C(X,ℝ)) (b : J → C(X,ℝ))
    (L : C(X,ℝ) →L[ℝ] ℝ) (n : ℕ) :
    0 ≤ both L (gram b ^ n * exponential 1 a) := by
  induction n generalizing L with
  | zero =>
    rw [pow_zero (gram b), one_mul (exponential 1 a)]
    exact ReflectionKernel.nonneg zero_le_one _ _
  | succ n ih =>
    rw [pow_succ' (gram b), mul_assoc (gram b)]
    have h : gram b * (gram b ^ n * exponential 1 a) =
        ∑ j, rankOne (b j) * (gram b ^ n * exponential 1 a) :=
      Finset.sum_mul Finset.univ (fun j => rankOne (b j)) _
    rw [h,map_sum]
    exact Finset.sum_nonneg fun j _ => by rw [both_rankOne_mul]; exact ih _

private theorem positive_series (a : I → C(X,ℝ)) (b : J → C(X,ℝ))
    (L : C(X,ℝ) →L[ℝ] ℝ) :
    ∃ c : ℕ → ℝ, (∀ n, 0 ≤ c n) ∧ ∀ t : ℝ,
      HasSum (fun n => c n * t^n) (both L (exponential 1 a * exponential t b)) := by
  refine ⟨fun n => (n.factorial : ℝ)⁻¹ * both L (gram b ^ n * exponential 1 a),
    fun n => mul_nonneg (by positivity) (positive_term a b L n),fun t => ?_⟩
  let M := ContinuousLinearMap.mul ℝ C(X,C(X,ℝ)) (exponential 1 a)
  have h := ((both L).comp M).hasSum (exponential_series t b)
  simp only [map_smul,smul_eq_mul,ContinuousLinearMap.comp_apply] at h
  have hm (K : C(X,C(X,ℝ))) : M K = K * exponential 1 a :=
    mul_comm (exponential 1 a) K
  refine h.congr_fun fun n => ?_
  rw [hm]
  ring

end Kernel

variable {I E : Type} [Fintype I] [Fintype E] (q : E → Charge I) {A d : E → ℝ}

private def read (p : Charge I) : C(I → Circle,ℝ) →L[ℝ] ℝ :=
  functional (product I) (realTest p 1) (ContinuousMap.id _)

/-- The factor two comes from the diameter of a replicated difference. -/
private theorem gram_covariance (ha : ∀ i, 0 ≤ A i) (p r : Charge I) :
    both (read (p*r) - read (p/r)) (exponential 1 (feature q A A 1)) =
      2 * partition q A 1 ^ 2 * mark (XY.fourier q A) p r := by
  let u := feature q A A 1
  have he (s t : Charge I) :
      pairing (read s) (read t) (exponential 1 u) =
        ReflectionKernel.integral (product I) 1 u u (realTest s 1) (realTest t 1) :=
    pairing_functional (product I) 1 u (realTest _ 1) (realTest _ 1)
      (ContinuousMap.id _) (ContinuousMap.id _)
  have hb : ReflectionKernel.integral (product I) 1 u u (realTest (p*r) 1)
      (realTest (p/r) 1) = coefficient q A r * coefficient q A p := by
    rw [mul_comm p r]
    exact gram_entry q ha r p
  rw [both_sub,he,he,he,he,hb,integral_comm (product I) 1 u u (realTest (p/r) 1)
    (realTest (p*r) 1),hb]
  unfold u
  rw [gram_diagonal q ha, gram_diagonal q ha]
  have hz := (XY.partition_pos q A 1).ne'
  unfold mark XY.fourier
  field_simp
  ring

omit [Fintype I] in
private theorem kernel_mul (ha : ∀ i, 0 ≤ A i) (hd : ∀ i, 0 ≤ d i)
    {t : ℝ} (ht : 0 ≤ t) :
    exponential 1 (feature q A A 1) * exponential t (feature q d d 1) =
      exponential 1 (feature q (A + t • d) (A + t • d) 1) := by
  have h : ∀ e, 0 ≤ (A + t • d) e := fun e => add_nonneg (ha _) (mul_nonneg ht (hd e))
  ext x y
  simp only [ContinuousMap.mul_apply,exponential_apply,← Real.exp_add,one_mul,
    Fintype.sum_prod_type, feature_dot q ha (fun _ => le_rfl),
    feature_dot q hd (fun _ => le_rfl),feature_dot q h (fun _ => le_rfl),
    Finset.mul_sum,← Finset.sum_add_distrib,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  exact congrArg Real.exp (Finset.sum_congr rfl fun _ _ => by ring)

theorem mark_series (ha : ∀ i, 0 ≤ A i) (hd : ∀ i, 0 ≤ d i) (p r : Charge I) :
    ∃ c : ℕ → ℝ, (∀ n, 0 ≤ c n) ∧ ∀ t : ℝ, 0 ≤ t →
      HasSum (fun n => c n * t^n)
        (2 * partition q (A + t • d) 1 ^ 2 * mark (XY.fourier q (A + t • d)) p r) := by
  obtain ⟨c,hc,hs⟩ := positive_series (feature q A A 1) (feature q d d 1)
    (read (p*r) - read (p/r))
  refine ⟨c,hc,fun t ht => ?_⟩
  rw [← gram_covariance q (A := A + t • d) (fun e => add_nonneg (ha e) (mul_nonneg ht (hd e))),
    ← kernel_mul q ha hd ht]
  exact hs t

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Enhance
end
