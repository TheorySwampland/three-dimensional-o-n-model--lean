module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.GaussianLimit
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence
public import Mathlib.MeasureTheory.Measure.FiniteMeasureProd

/-! Independence of the limiting readings in longitudinal-zero/sparse.md,
lines 10–17 and 83–87. As in OrderedPhase.FieldUnique, each linear form
on the finite evaluation vector is evaluation at a single test. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.Sparse

open MeasureTheory ProbabilityTheory

variable {N : ℕ+} {A : LinearMap.BilinForm ℝ (SpinSpace N)} {μ : FieldLaw N}
    {I : Type*} [Fintype I]

theorem hasGaussianLaw_newton_eval (h : IsNewtonField A μ) (g : I → SpinTest N) :
    HasGaussianLaw (fun ω : Field N => fun i => ω (g i)) μ.toMeasure := by
  classical
  let X (ω : Field N) (i : I) := ω (g i)
  have hx : Measurable X :=
    Measurable.of_eval fun i => (continuous_eval_const (g i)).measurable
  refine ⟨hx.aemeasurable, isGaussian_of_isGaussian_map fun L => ?_⟩
  let a (i : I) := L (Pi.single i 1)
  have he : L ∘ X = fun ω : Field N => ω (∑ i, a i • g i) := by
    funext ω
    rw [Function.comp_apply, ← Finset.univ_sum_single (X ω), map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hs : Pi.single i (X ω i) = X ω i • (Pi.single i 1 : I → ℝ) := by
      rw [← Pi.single_smul, smul_eq_mul, mul_one]
    rw [hs, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm]
  change IsGaussian ((μ.toMeasure.map X).map L)
  rw [Measure.map_map L.continuous.measurable hx, he]
  exact h.gaussian _

theorem indep_newton_eval (h : IsNewtonField A μ) (f : SpinTest N) (g : I → SpinTest N)
    (hpair : ∀ i, vectorPair A f (g i) = 0) :
    IndepFun (fun ω : Field N => ω f)
      (fun ω : Field N => WithLp.toLp 2 (fun i => ω (g i))) μ.toMeasure := by
  let X (_ : Unit) (ω : Field N) := ω f
  let Y (i : I) (ω : Field N) := ω (g i)
  let tests := Sum.elim (fun _ : Unit => f) g
  have hxy : IsGaussianProcess (Sum.elim X Y) μ.toMeasure := by
    have he : Sum.elim X Y = fun s ω => ω (tests s) := by
      funext s
      cases s <;> rfl
    rw [he]
    exact ⟨fun S => hasGaussianLaw_newton_eval h (fun s : ↥S => tests s.val)⟩
  have hcov (_ : Unit) (i : I) : covariance (fun ω : Field N => ω f) (Y i) μ.toMeasure = 0 := by
    simp only [covariance, Y, h.centered, sub_zero, h.pair, hpair]
  have hi := hxy.indepFun_of_covariance_eq_zero
    (fun _ => (continuous_eval_const f).measurable.aemeasurable)
    (fun i => (continuous_eval_const (g i)).measurable.aemeasurable) hcov
  exact hi.comp (measurable_pi_apply ()) (PiLp.continuous_toLp 2 (fun _ : I => ℝ)).measurable

theorem map_newton_eval_eq_prod (h : IsNewtonField A μ) (f : SpinTest N) (g : I → SpinTest N)
    (hpair : ∀ i, vectorPair A f (g i) = 0) :
    μ.map (fun ω => (ω f, WithLp.toLp 2 (fun i => ω (g i)))) =
      (μ.map (fun ω => ω f)).prod (μ.map (fun ω => WithLp.toLp 2 (fun i => ω (g i)))) := by
  have hx : Measurable (fun ω : Field N => ω f) := (continuous_eval_const f).measurable
  have hy : Measurable (fun ω : Field N => WithLp.toLp 2 (fun i => ω (g i))) :=
    (PiLp.continuous_toLp 2 (fun _ : I => ℝ)).measurable.comp
      (Measurable.of_eval fun i => (continuous_eval_const (g i)).measurable)
  apply ProbabilityMeasure.toMeasure_injective
  exact (indepFun_iff_map_prod_eq_prod_map_map hx.aemeasurable hy.aemeasurable).mp
    (indep_newton_eval h f g hpair)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.Sparse
end
