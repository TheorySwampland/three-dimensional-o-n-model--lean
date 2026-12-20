module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.HighMoment
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.Projection

/-! The two overlap estimates for nested projections, longitudinal-zero/sparse.md,
lines 46–72. The intermediate band lies in the first residual subspace.
The exponential error uses the trace cost of the smaller residual subspace. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.Sparse

open MeasureTheory
open scoped InnerProductSpace

variable {I Ω : Type*} [Fintype I]
  {K P₀ P : EuclideanSpace ℝ I →ₗ[ℝ] EuclideanSpace ℝ I} {u : Ω → EuclideanSpace ℝ I}

def residual (K P : EuclideanSpace ℝ I →ₗ[ℝ] EuclideanSpace ℝ I) :=
  (1 - P).comp (K.comp (1 - P))

def cost (K P : EuclideanSpace ℝ I →ₗ[ℝ] EuclideanSpace ℝ I) : ℝ :=
  LinearMap.trace ℝ (EuclideanSpace ℝ I) ((residual K P).comp (residual K P))

def overlap (s : ℝ) (T : EuclideanSpace ℝ I →ₗ[ℝ] EuclideanSpace ℝ I)
    (u : Ω → EuclideanSpace ℝ I) (z : Ω × Ω) : ℝ :=
  Real.exp (s * ⟪T (u z.1),T (u z.2)⟫_ℝ)

theorem continuous_overlap [TopologicalSpace Ω] (s : ℝ)
    (T : EuclideanSpace ℝ I →ₗ[ℝ] EuclideanSpace ℝ I) (hu : Continuous u) :
    Continuous (overlap s T u) := by
  have ht := T.continuous_of_finiteDimensional.comp hu
  exact (((ht.comp continuous_fst).inner (𝕜 := ℝ) (ht.comp continuous_snd)).const_mul s).rexp

theorem overlap_sq (s : ℝ) (T : EuclideanSpace ℝ I →ₗ[ℝ] EuclideanSpace ℝ I)
    (u : Ω → EuclideanSpace ℝ I) (z : Ω × Ω) :
    (overlap s T u z)^2 = overlap (2*s) T u z := by
  rw [overlap, overlap, sq, ← Real.exp_add, mul_assoc, two_mul]

theorem residual_symmetric (h : K.IsSymmetric) (hP : IsProjection P) :
    (residual K P).IsSymmetric := compression_symmetric h hP.one_sub.symm

theorem cost_nonneg (h : K.IsSymmetric) (hP : IsProjection P) : 0 ≤ cost K P := by
  rw [cost, trace_square (residual_symmetric h hP)]
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem cost_mono (h : K.IsSymmetric) (h₀ : IsProjection P₀) (hP : IsProjection P)
    (hn : ∀ x, P (P₀ x) = P₀ x) : cost K P ≤ cost K P₀ := by
  have hleft (x) : (1-P) ((1-P₀) x) = (1-P) x :=
    DFunLike.congr_fun (one_sub_comp_one_sub hn) x
  have hright (x) : (1-P₀) ((1-P) x) = (1-P) x := by
    simp only [LinearMap.sub_apply, one_apply_eq_self, map_sub, hP.nested h₀ hn,
      sub_sub_sub_cancel_right]
  have he : residual (residual K P₀) P = residual K P := by
    apply LinearMap.ext
    intro x
    simp only [residual, LinearMap.comp_apply, hleft, hright]
  have ht : cost (residual K P₀) P ≤ cost K P₀ :=
    trace_compression_square_le (residual_symmetric h h₀) hP.one_sub.symm hP.one_sub.norm_le
  simpa only [cost, he] using ht

variable [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω]
  (μ : Measure Ω) [IsProbabilityMeasure μ]

theorem overlap_sq_le (hu : Continuous u) (h : K.IsSymmetric) (hp : ∀ v, 0 ≤ ⟪v,K v⟫_ℝ)
    (hm : ∀ v, (∫ x, Real.exp ⟪v,u x⟫_ℝ ∂μ) ≤ Real.exp (⟪v,K v⟫_ℝ / 2))
    (h₀ : IsProjection P₀) (hP : IsProjection P) (hn : ∀ x, P (P₀ x) = P₀ x)
    (s : ℝ) (hs : (2*s)^2 * cost K P₀ ≤ 1/2) :
    (∫ z, (overlap s (P-P₀) u z)^2 ∂μ.prod μ) ≤ Real.exp ((2*s)^2 * cost K P₀) := by
  have hd := hP.sub h₀ hn
  have hc := (1-P₀).continuous_of_finiteDimensional.comp hu
  have he (x) : (P-P₀) ((1-P₀) x) = (P-P₀) x := DFunLike.congr_fun (sub_comp_one_sub h₀ hn) x
  have hb := compressed_exp_le μ hc (residual_symmetric h h₀)
    (compression_positive h₀.one_sub.symm hp) (mgf_compression_le h₀.one_sub.symm hm)
    (le_refl (cost K P₀)) hd.symm hd.norm_le (2*s) hs
  simp_rw [overlap_sq]
  simpa only [Function.comp_apply, he, overlap] using hb

theorem overlap_error_le (hu : Continuous u) (h : K.IsSymmetric) (hp : ∀ v, 0 ≤ ⟪v,K v⟫_ℝ)
    (hm : ∀ v, (∫ x, Real.exp ⟪v,u x⟫_ℝ ∂μ) ≤ Real.exp (⟪v,K v⟫_ℝ / 2))
    (hP : IsProjection P) (s : ℝ) (hs : (2*s)^2 * cost K P ≤ 1/2) :
    (∫ z, (overlap s (1-P) u z - 1)^2 ∂μ.prod μ) ≤
      2 * (Real.exp ((2*s)^2 * cost K P) - 1) := by
  have hc := (1-P).continuous_of_finiteDimensional.comp hu
  have hb := compressed_error_le μ hc (residual_symmetric h hP)
    (compression_positive hP.one_sub.symm hp) (mgf_compression_le hP.one_sub.symm hm)
    (le_refl (cost K P)) hP.one_sub.symm hP.one_sub.norm_le s hs
  simpa only [Function.comp_apply, hP.one_sub.idem, overlap] using hb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.Sparse
end
