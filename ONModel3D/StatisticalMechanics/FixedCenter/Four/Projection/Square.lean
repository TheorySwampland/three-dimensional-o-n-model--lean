module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Band.Square

/-! Exponential version of the low-dimensional projection estimate in
`response/entropy.md`. A positive contraction can be used in place of the
spectral projection, with its trace in place of the rank. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Projection

open MeasureTheory PhaseDiagram
open scoped InnerProductSpace

variable {I : Type*} [Fintype I] {Ω : Type*} [MeasurableSpace Ω]

/-- A quadratic envelope for all linear moments at a prescribed scale. -/
def Envelope (μ : Measure Ω) (Z : Ω → EuclideanSpace ℝ I) (P A : ℝ) : Prop :=
  ∀ w, (∫ x, Real.exp ⟪w, Z x⟫_ℝ ∂μ) ≤ Real.exp (P + A * ‖w‖ ^ 2)

variable {μ : Measure Ω} {Z : Ω → EuclideanSpace ℝ I} {P A L t : ℝ}
  {B : EuclideanSpace ℝ I →ₗ[ℝ] EuclideanSpace ℝ I}

private theorem coordinates (h : Envelope μ Z P A)
    (U : EuclideanSpace ℝ I ≃ₗᵢ[ℝ] EuclideanSpace ℝ I) (b v : I → ℝ) :
    (∫ x, Real.exp (∑ i, v i * (b i * U (Z x) i)) ∂μ) ≤
      Real.exp (P + A * ∑ i, b i ^ 2 * (v i) ^ 2) := by
  let w := WithLp.toLp 2 (fun i => v i * b i)
  have hw (x : Ω) : ⟪U.symm w, Z x⟫_ℝ = ∑ i, v i * (b i * U (Z x) i) := by
    rw [← U.inner_map_map, U.apply_symm_apply, PiLp.inner_apply]
    simp only [w, Real.inner_apply, mul_assoc]
  have he := h (U.symm w)
  simp only [hw, LinearIsometryEquiv.norm_map, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs,
    sq_abs] at he
  refine he.trans_eq ?_
  congr 3
  exact Finset.sum_congr rfl fun i _ => by change (v i * b i) ^ 2 = _; ring

variable [TopologicalSpace Ω] [CompactSpace Ω] [OpensMeasurableSpace Ω] [IsFiniteMeasure μ]

theorem Envelope.square (h : Envelope μ Z P A) (hZ : Continuous Z) (hA : 0 ≤ A)
    (hB : B.IsSymmetric) (hp : ∀ v, 0 ≤ ⟪v, B v⟫_ℝ) (hL : 0 ≤ L)
    (hu : ∀ v, ⟪v, B v⟫_ℝ ≤ L * ‖v‖ ^ 2) (ht : 0 ≤ t) (hs : 4*A*t*L ≤ 1/2) :
    (∫ x, Real.exp (t * ⟪Z x, B (Z x)⟫_ℝ) ∂μ) ≤
      Real.exp (P + 4*A*t * LinearMap.trace ℝ (EuclideanSpace ℝ I) B) := by
  obtain ⟨U,b,hb,he,hq⟩ := Quenched.exists_spectrum hB hp hu
  let Y (i : I) (x : Ω) := √(b i) * U (Z x) i
  have hc (i : I) : Continuous (Y i) :=
    ((PiLp.continuous_apply 2 (fun _ : I => ℝ) i).comp (U.continuous.comp hZ)).const_mul _
  have hy (x : Ω) : ⟪Z x, B (Z x)⟫_ℝ = ∑ i, (Y i x) ^ 2 := by
    rw [hq]
    exact Finset.sum_congr rfl fun i _ => by unfold Y; rw [mul_pow, Real.sq_sqrt (hb i).1]
  have hr (i : I) : √(b i) ∈ Set.Icc 0 (√L) :=
    ⟨Real.sqrt_nonneg _, Real.sqrt_le_sqrt (hb i).2⟩
  have hsmall : 4*A*t*(√L)^2 ≤ 1/2 := by rwa [Real.sq_sqrt hL]
  have hn := Five.Band.integral_square μ hA ht hc hr (coordinates h U (fun i => √(b i))) hsmall
  simp only [Real.sq_sqrt (hb _).1, he] at hn
  simp only [hy]
  exact hn

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Projection
end
