module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Charge.Trace
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Chebyshev

/-! Exponentials of finite Gram kernels. Two feature maps give a mixed kernel
whose form is bounded by the forms of the two diagonal kernels. This is the
finite-dimensional comparison of continuity/smooth-charge.md, lines 56–66,
carried out on the tensor powers of the features. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Charge

open MeasureTheory Filter
open scoped ComplexConjugate Topology

variable {Y A : Type*} [TopologicalSpace Y] [CompactSpace Y] [R1Space Y] [MeasurableSpace Y]
  [BorelSpace Y] [SecondCountableTopology Y] [Fintype A] {μ : Measure Y} [IsFiniteMeasure μ]

/-- The Gram kernel of two finite families of continuous functions. -/
def gram (Φ Ψ : A → C(Y, ℂ)) : C(Y × Y, ℂ) :=
  ⟨fun p => ∑ a, conj (Φ a p.1) * Ψ a p.2, continuous_finsetSum _ fun a _ =>
    (Complex.continuous_conj.comp ((Φ a).continuous.comp continuous_fst)).mul
      ((Ψ a).continuous.comp continuous_snd)⟩

/-- The pointwise exponential of a kernel. -/
def expKernel (G : C(Y × Y, ℂ)) : C(Y × Y, ℂ) := ⟨fun p => Complex.exp (G p), G.continuous.cexp⟩

omit [MeasurableSpace Y] [BorelSpace Y] in
theorem expKernel_eq (G : C(Y × Y, ℂ)) : expKernel G = NormedSpace.exp G := by
  ext p
  have hs := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) G
  have hp := hs.mapL (ContinuousMap.evalCLM ℂ p)
  have hr := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (G p)
  rw [← Complex.exp_eq_exp_ℂ] at hr
  exact hr.unique hp

/-- The value of a tensor power of the features in a function. -/
def amplitude (μ : Measure Y) (Φ : A → C(Y, ℂ)) (f : C(Y, ℂ)) (n : ℕ) (w : Fin n → A) : ℂ :=
  ∫ y, (∏ k, Φ (w k) y) * f y ∂μ

theorem dot_gram_pow (Φ Ψ : A → C(Y, ℂ)) (f g : C(Y, ℂ)) (n : ℕ) :
    dot μ f (op μ ((gram Φ Ψ)^n) g) =
      ∑ w : Fin n → A, conj (amplitude μ Φ f n w) * amplitude μ Ψ g n w := by
  have hf (w : Fin n → A) : Continuous fun x => conj (f x) * ∏ k, conj (Φ (w k) x) :=
    (Complex.continuous_conj.comp f.continuous).mul (continuous_finsetProd _ fun k _ =>
      Complex.continuous_conj.comp (Φ (w k)).continuous)
  have hg (w : Fin n → A) : Continuous fun y => (∏ k, Ψ (w k) y) * g y :=
    (continuous_finsetProd _ fun k _ => (Ψ (w k)).continuous).mul g.continuous
  have he (x y : Y) : conj (f x) * ((gram Φ Ψ)^n) (x, y) * g y =
      ∑ w : Fin n → A, (conj (f x) * ∏ k, conj (Φ (w k) x)) * ((∏ k, Ψ (w k) y) * g y) := by
    change conj (f x) * (∑ a, conj (Φ a x) * Ψ a y)^n * g y = _
    rw [Fintype.sum_pow, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Finset.prod_mul_distrib]
    ring
  rw [dot_op]
  simp only [he]
  have h1 (x : Y) : (∫ y, ∑ w : Fin n → A, (conj (f x) * ∏ k, conj (Φ (w k) x)) *
      ((∏ k, Ψ (w k) y) * g y) ∂μ) =
      ∑ w : Fin n → A, (conj (f x) * ∏ k, conj (Φ (w k) x)) * amplitude μ Ψ g n w := by
    rw [integral_finsetSum _ fun w _ => integrable_of_continuous μ ((hg w).const_mul _)]
    simp only [integral_const_mul, amplitude]
  simp only [h1]
  rw [integral_finsetSum _ fun w _ => integrable_of_continuous μ ((hf w).mul_const _)]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [integral_mul_const]
  refine congrArg (· * amplitude μ Ψ g n w) ?_
  rw [amplitude, ← integral_conj]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [map_mul, map_prod, mul_comm]

/-- The truncated exponential series in the features. -/
def partialForm (μ : Measure Y) (Φ Ψ : A → C(Y, ℂ)) (f g : C(Y, ℂ)) (m : ℕ) : ℂ :=
  ∑ n ∈ Finset.range m, ((n.factorial : ℂ))⁻¹ *
    ∑ w : Fin n → A, conj (amplitude μ Φ f n w) * amplitude μ Ψ g n w

theorem tendsto_partialForm (Φ Ψ : A → C(Y, ℂ)) (f g : C(Y, ℂ)) :
    Tendsto (partialForm μ Φ Ψ f g) atTop (𝓝 (dot μ f (op μ (expKernel (gram Φ Ψ)) g))) := by
  let L : C(Y × Y, ℂ) →L[ℂ] ℂ := (dotRight μ f).comp ((op μ).flip g)
  have hs := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (gram Φ Ψ)).mapL L
  rw [← expKernel_eq] at hs
  refine hs.tendsto_sum_nat.congr fun m => Finset.sum_congr rfl fun n _ => ?_
  rw [map_smul, smul_eq_mul, ← dot_gram_pow]
  rfl

omit [CompactSpace Y] [R1Space Y] [BorelSpace Y] [SecondCountableTopology Y] [IsFiniteMeasure μ] in
theorem partialForm_self (Φ : A → C(Y, ℂ)) (f : C(Y, ℂ)) (m : ℕ) :
    partialForm μ Φ Φ f f m = ((∑ n ∈ Finset.range m, ∑ w : Fin n → A,
      ((n.factorial : ℝ))⁻¹ * ‖amplitude μ Φ f n w‖^2 : ℝ) : ℂ) := by
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Finset.mul_sum, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [mul_comm (conj _), Complex.mul_conj, Complex.normSq_eq_norm_sq]
  push_cast
  rfl

omit [CompactSpace Y] [R1Space Y] [BorelSpace Y] [SecondCountableTopology Y] [IsFiniteMeasure μ] in
theorem partialForm_schwarz (Φ Ψ : A → C(Y, ℂ)) (f g : C(Y, ℂ)) (m : ℕ) :
    ‖partialForm μ Φ Ψ f g m‖^2 ≤
      (partialForm μ Φ Φ f f m).re * (partialForm μ Ψ Ψ g g m).re := by
  rw [partialForm_self, partialForm_self, Complex.ofReal_re, Complex.ofReal_re]
  let a := fun p : (Σ n : ℕ, Fin n → A) =>
    Real.sqrt ((p.1.factorial : ℝ))⁻¹ * ‖amplitude μ Φ f p.1 p.2‖
  let b := fun p : (Σ n : ℕ, Fin n → A) =>
    Real.sqrt ((p.1.factorial : ℝ))⁻¹ * ‖amplitude μ Ψ g p.1 p.2‖
  let S := (Finset.range m).sigma fun n => (Finset.univ : Finset (Fin n → A))
  have hp (n : ℕ) : 0 ≤ ((n.factorial : ℝ))⁻¹ := by positivity
  have h1 : ‖partialForm μ Φ Ψ f g m‖ ≤ ∑ p ∈ S, a p * b p := by
    rw [Finset.sum_sigma]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => ?_)
    rw [Finset.mul_sum]
    refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun w _ => ?_)
    rw [norm_mul, norm_mul, RCLike.norm_conj, norm_inv, Complex.norm_natCast]
    change _ = Real.sqrt _ * _ * (Real.sqrt _ * _)
    rw [mul_mul_mul_comm, Real.mul_self_sqrt (hp n)]
  have h2 : ∑ p ∈ S, a p^2 = ∑ n ∈ Finset.range m, ∑ w : Fin n → A,
      ((n.factorial : ℝ))⁻¹ * ‖amplitude μ Φ f n w‖^2 := by
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun w _ => ?_
    change (Real.sqrt _ * _)^2 = _
    rw [mul_pow, Real.sq_sqrt (hp n)]
  have h3 : ∑ p ∈ S, b p^2 = ∑ n ∈ Finset.range m, ∑ w : Fin n → A,
      ((n.factorial : ℝ))⁻¹ * ‖amplitude μ Ψ g n w‖^2 := by
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun w _ => ?_
    change (Real.sqrt _ * _)^2 = _
    rw [mul_pow, Real.sq_sqrt (hp n)]
  rw [← h2, ← h3]
  exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)

/-- The mixed exponential kernel is bounded by the two diagonal kernels. -/
theorem feature_schwarz (Φ Ψ : A → C(Y, ℂ)) (f g : C(Y, ℂ)) :
    ‖dot μ f (op μ (expKernel (gram Φ Ψ)) g)‖^2 ≤
      (dot μ f (op μ (expKernel (gram Φ Φ)) f)).re *
        (dot μ g (op μ (expKernel (gram Ψ Ψ)) g)).re :=
  le_of_tendsto_of_tendsto' ((tendsto_partialForm Φ Ψ f g).norm.pow 2)
    (((Complex.continuous_re.tendsto _).comp (tendsto_partialForm Φ Φ f f)).mul
      ((Complex.continuous_re.tendsto _).comp (tendsto_partialForm Ψ Ψ g g)))
    (partialForm_schwarz Φ Ψ f g)

omit [CompactSpace Y] [R1Space Y] [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y] in
theorem hermitian_gram (Φ : A → C(Y, ℂ)) : Hermitian (expKernel (gram Φ Φ)) := by
  intro x y
  change Complex.exp (∑ a, conj (Φ a y) * Φ a x) = conj (Complex.exp (∑ a, conj (Φ a x) * Φ a y))
  rw [← Complex.exp_conj, map_sum]
  simp only [map_mul, Complex.conj_conj, mul_comm]

theorem positive_gram (Φ : A → C(Y, ℂ)) : Positive μ (op μ (expKernel (gram Φ Φ))) where
  symm := (hermitian_gram Φ).dot_op_left
  nonneg f := ge_of_tendsto'
    ((Complex.continuous_re.tendsto _).comp (tendsto_partialForm Φ Φ f f)) fun m => by
      rw [Function.comp_apply, partialForm_self, Complex.ofReal_re]
      exact Finset.sum_nonneg fun n _ => Finset.sum_nonneg fun w _ => by positivity

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Charge
end
