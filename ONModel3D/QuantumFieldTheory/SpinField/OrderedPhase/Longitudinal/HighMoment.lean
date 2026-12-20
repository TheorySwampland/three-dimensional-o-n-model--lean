module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.Compression
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.OverlapMoment
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.ExpError

/-! Uniform replica bounds and the high-frequency limit (3) of
longitudinal-zero/sparse.md, lines 48–60. Compression preserves the
trace bound on the squared covariance. The index space may vary
while the law of the two independent samples stays fixed. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.Sparse

open MeasureTheory Filter
open scoped InnerProductSpace Topology

variable {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω]
  [OpensMeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

section Fixed

variable {I : Type*} [Fintype I] {Z : Ω → EuclideanSpace ℝ I}
  {K T : EuclideanSpace ℝ I →ₗ[ℝ] EuclideanSpace ℝ I} {D : ℝ}

theorem compressed_exp_le (hZ : Continuous Z) (h : K.IsSymmetric)
    (hp : ∀ v, 0 ≤ ⟪v,K v⟫_ℝ)
    (hm : ∀ v, (∫ x, Real.exp ⟪v,Z x⟫_ℝ ∂μ) ≤ Real.exp (⟪v,K v⟫_ℝ / 2))
    (hD : LinearMap.trace ℝ (EuclideanSpace ℝ I) (K.comp K) ≤ D)
    (hT : T.IsSymmetric) (hnorm : ∀ v, ‖T v‖ ≤ ‖v‖) (s : ℝ) (hs : s^2 * D ≤ 1/2) :
    (∫ z : Ω × Ω, Real.exp (s * ⟪T (Z z.1),T (Z z.2)⟫_ℝ) ∂μ.prod μ) ≤ Real.exp (s^2 * D) := by
  have h0 : 0 ≤ D := by
    refine le_trans ?_ hD
    rw [trace_square h]
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  let B := T.comp (K.comp T)
  have hb : B.IsSymmetric := compression_symmetric h hT
  have htr : LinearMap.trace ℝ (EuclideanSpace ℝ I) (B.comp B) ≤ D :=
    (trace_compression_square_le h hT hnorm).trans hD
  have hu (v) : ⟪v,B v⟫_ℝ ≤ Real.sqrt D * ‖v‖^2 :=
    (inner_le_sqrt_trace_square hb v).trans
      (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt htr) (sq_nonneg _))
  have hm' (v) : (∫ x, Real.exp ⟪v,T (Z x)⟫_ℝ ∂μ) ≤ Real.exp (⟪v,B v⟫_ℝ / 2) := by
    simp only [B, LinearMap.comp_apply, ← hT v]
    exact hm (T v)
  have hTZ : Continuous (fun x => T (Z x)) := T.continuous_of_finiteDimensional.comp hZ
  have hs' : s^2 * (Real.sqrt D)^2 ≤ 1/2 := by rwa [Real.sq_sqrt h0]
  exact (replica_prod_exp_le μ hTZ hb (compression_positive hT hp) hu hm' s hs').trans
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left htr (sq_nonneg _)))

theorem compressed_error_le (hZ : Continuous Z) (h : K.IsSymmetric)
    (hp : ∀ v, 0 ≤ ⟪v,K v⟫_ℝ)
    (hm : ∀ v, (∫ x, Real.exp ⟪v,Z x⟫_ℝ ∂μ) ≤ Real.exp (⟪v,K v⟫_ℝ / 2))
    (hD : LinearMap.trace ℝ (EuclideanSpace ℝ I) (K.comp K) ≤ D)
    (hT : T.IsSymmetric) (hnorm : ∀ v, ‖T v‖ ≤ ‖v‖) (s : ℝ) (hs : (2*s)^2 * D ≤ 1/2) :
    (∫ z : Ω × Ω, (Real.exp (s * ⟪T (Z z.1),T (Z z.2)⟫_ℝ) - 1)^2 ∂μ.prod μ) ≤
      2 * (Real.exp ((2*s)^2 * D) - 1) := by
  have hTZ : Continuous (fun x => T (Z x)) := T.continuous_of_finiteDimensional.comp hZ
  have hn : (-2*s)^2 * D ≤ 1/2 := by rwa [neg_mul, neg_sq]
  refine integral_exp_sub_one_sq_le (μ.prod μ)
    (Y := fun z => s * ⟪T (Z z.1),T (Z z.2)⟫_ℝ) ?_ ?_ ?_ ?_
  · simpa only [mul_assoc] using integrable_replica_exp μ hTZ (2*s)
  · simpa only [mul_assoc] using integrable_replica_exp μ hTZ (-2*s)
  · simpa only [mul_assoc] using compressed_exp_le μ hZ h hp hm hD hT hnorm (2*s) hs
  · simpa only [mul_assoc, neg_mul, neg_sq] using
      compressed_exp_le μ hZ h hp hm hD hT hnorm (-2*s) hn

end Fixed

theorem tendsto_compressed_error {ι : Type*} {l : Filter ι}
    {I : ι → Type*} [∀ i, Fintype (I i)] {Z : ∀ i, Ω → EuclideanSpace ℝ (I i)}
    {K T : ∀ i, EuclideanSpace ℝ (I i) →ₗ[ℝ] EuclideanSpace ℝ (I i)} {D : ι → ℝ}
    (hZ : ∀ i, Continuous (Z i)) (h : ∀ i, (K i).IsSymmetric)
    (hp : ∀ i v, 0 ≤ ⟪v,K i v⟫_ℝ)
    (hm : ∀ i v, (∫ x, Real.exp ⟪v,Z i x⟫_ℝ ∂μ) ≤ Real.exp (⟪v,K i v⟫_ℝ / 2))
    (hD : ∀ i, LinearMap.trace ℝ (EuclideanSpace ℝ (I i)) ((K i).comp (K i)) ≤ D i)
    (hT : ∀ i, (T i).IsSymmetric) (hnorm : ∀ i v, ‖T i v‖ ≤ ‖v‖)
    (s : ℝ) (hd : Tendsto D l (𝓝 0)) :
    Tendsto (fun i => ∫ z : Ω × Ω, (Real.exp
      (s * ⟪T i (Z i z.1),T i (Z i z.2)⟫_ℝ) - 1)^2 ∂μ.prod μ) l (𝓝 0) := by
  have he := hd.const_mul ((2*s)^2)
  rw [mul_zero] at he
  have ht := (he.rexp.sub_const 1).const_mul 2
  rw [Real.exp_zero, sub_self, mul_zero] at ht
  refine squeeze_zero' (Eventually.of_forall fun _ => integral_nonneg fun _ => sq_nonneg _) ?_ ht
  filter_upwards [he.eventually_le_const (by norm_num : (0 : ℝ) < 1/2)] with i hi
  exact compressed_error_le μ (hZ i) (h i) (hp i) (hm i) (hD i) (hT i) (hnorm i) s hi

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.Sparse
end
