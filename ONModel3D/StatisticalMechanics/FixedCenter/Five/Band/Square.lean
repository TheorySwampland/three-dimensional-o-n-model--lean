module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched.SquareBound

/-! Gaussian linearization in `centerstep/repeat.md`. A field-independent cost in
the exponential bound for linear sources passes unchanged to the bound for squares. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Band

open MeasureTheory PhaseDiagram Quenched
open scoped InnerProductSpace

variable {I : Type*} [Fintype I] {A t L P : ℝ}
  {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω]
  [OpensMeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]

theorem integral_square (hA : 0 ≤ A) (ht : 0 ≤ t) {Z : I → Ω → ℝ}
    (hZ : ∀ i, Continuous (Z i)) {b : I → ℝ} (hb : ∀ i, b i ∈ Set.Icc 0 L)
    (hm : ∀ v : I → ℝ, (∫ x, Real.exp (∑ i, v i * Z i x) ∂μ) ≤
      Real.exp (P + A * ∑ i, b i ^ 2 * (v i) ^ 2))
    (hs : 4 * A * t * L ^ 2 ≤ 1 / 2) :
    (∫ x, Real.exp (t * ∑ i, (Z i x) ^ 2) ∂μ) ≤
      Real.exp (P + 4 * A * t * ∑ i, b i ^ 2) := by
  have hsmall (i : I) : 2 * (A * (2 * t)) * (b i) ^ 2 ≤ 1 / 2 := by
    rw [show 2 * (A * (2 * t)) = 4 * A * t by ring]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hb i).1 (hb i).2 2)
      (by positivity)).trans hs
  obtain ⟨hi, h⟩ := gaussian_square_pi (fun i => b i ^ 2)
    (show 0 ≤ A * (2 * t) by positivity) (fun i => sq_nonneg _) hsmall
  rw [integral_linearize_average μ ht hZ, Real.exp_add,
    show 4 * A * t = 2 * (A * (2 * t)) by ring]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (Real.exp_pos _).le)
  rw [← integral_const_mul]
  refine integral_mono (integrable_linearize_average μ ht hZ) (hi.const_mul _) fun g => ?_
  have hg := hm (fun i => Real.sqrt (2*t) * g i)
  simp only [mul_assoc, ← Finset.mul_sum, mul_pow, Real.sq_sqrt (by positivity : 0 ≤ 2*t)] at hg
  refine hg.trans_eq ?_
  rw [← Real.exp_add]
  congr 1
  rw [mul_assoc A (2*t), Finset.mul_sum (s := Finset.univ) _ (2*t)]
  simp only [mul_assoc, mul_left_comm]

variable {S : EuclideanSpace ℝ I →ₗ[ℝ] EuclideanSpace ℝ I}

/-- The diagonal squares in an orthonormal basis are bounded by the squared
Hilbert–Schmidt norm. This applies to the spectral decomposition from `Quenched`. -/
theorem diagonal_le_trace (hS : S.IsSymmetric)
    (U : EuclideanSpace ℝ I ≃ₗᵢ[ℝ] EuclideanSpace ℝ I) (b : I → ℝ)
    (hb : ∀ i, 0 ≤ b i) (he : ∀ x, ⟪x, S x⟫_ℝ = ∑ i, b i * (U x i) ^ 2) :
    (∑ i, b i ^ 2) ≤ LinearMap.trace ℝ (EuclideanSpace ℝ I) (S ∘ₗ S) := by
  classical
  let V := (EuclideanSpace.basisFun I ℝ).map U.symm
  rw [LinearMap.trace_eq_sum_inner _ V]
  refine Finset.sum_le_sum fun i _ => ?_
  have hu : U (V i) = EuclideanSpace.single i 1 := by
    rw [show V i = U.symm ((EuclideanSpace.basisFun I ℝ) i) from OrthonormalBasis.map_apply _ _ _,
      U.apply_symm_apply, EuclideanSpace.basisFun_apply]
  have h := real_inner_le_norm (V i) (S (V i))
  rw [he, hu, V.norm_eq_one, one_mul, Finset.sum_eq_single i] at h
  · simp only [EuclideanSpace.single, PiLp.single_apply, ite_true, one_pow, mul_one] at h
    rw [LinearMap.comp_apply, ← hS, real_inner_self_eq_norm_sq]
    exact pow_le_pow_left₀ (hb i) h _
  · intro j _ hji
    simp [EuclideanSpace.single, hji]
  · simp

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Band
end
