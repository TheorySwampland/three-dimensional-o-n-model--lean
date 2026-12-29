module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Decay.Entropy
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Fitted
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-! Diagonal contractions in the joint digit state are the actual
bounded functions of the two digit records. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Reading

open Matrix Finset MeasureTheory UniqueCFT.Entropy
open Decay (realCovariance real_of_information)
open scoped Kronecker Matrix.Norms.L2Operator

variable {ι : Type} [DecidableEq ι] (μ : ProbabilityMeasure (ι → Bool))
  {s t U : Finset ι}

theorem integral_table {D : Finset ι} (f : UniqueCFT.Entropy.Pattern D → ℝ) :
    (∑ p, UniqueCFT.Entropy.weight μ p * f p) = ∫ ω, f (readPattern D ω) ∂μ.toMeasure := by
  have hm : Measurable (readPattern D) := Measurable.of_eval fun _ => measurable_pi_apply _
  calc
    _ = ∫ p, f p ∂μ.toMeasure.map (readPattern D) := by
      rw [integral_fintype Integrable.of_finite]
      refine sum_congr rfl fun p _ => ?_
      rw [smul_eq_mul,Measure.real,Measure.map_apply hm (measurableSet_singleton p)]
      rfl
    _ = _ := integral_map hm.aemeasurable (measurable_of_countable f).aestronglyMeasurable

private theorem trace_table (D E : Finset ι) (f : UniqueCFT.Entropy.Pattern D → ℝ) :
    (reduction μ D E * diagonal f).trace = ∫ ω, f (readPattern D ω) ∂μ.toMeasure := by
  rw [← integral_table μ f]
  simp only [Matrix.trace,Matrix.diag_apply,mul_diagonal,reduction_diag,UniqueCFT.Entropy.weight]

private theorem matrix_read (hd : Disjoint s t) (hu : s ∪ t ⊆ U)
    (f : UniqueCFT.Entropy.Pattern s → ℝ) (g : UniqueCFT.Entropy.Pattern t → ℝ) :
    realCovariance (Mutual.finiteJoint μ U hd) (diagonal f) (diagonal g) =
      (∫ ω, f (readPattern s ω)*g (readPattern t ω) ∂μ.toMeasure) -
        (∫ ω, f (readPattern s ω) ∂μ.toMeasure) * (∫ ω, g (readPattern t ω) ∂μ.toMeasure) := by
  unfold realCovariance
  rw [Mutual.product_finiteJoint μ U hd hu,← mul_kronecker_mul,trace_kronecker,
    trace_table,trace_table,diagonal_kronecker_diagonal]
  congr 1
  let e := split hd (rfl : s ∪ t = s ∪ t)
  let F (v : UniqueCFT.Entropy.Pattern (s ∪ t)) := f (e v).1 * g (e v).2
  calc
    _ = ∑ p : UniqueCFT.Entropy.Pattern (s ∪ t), UniqueCFT.Entropy.weight μ p * F p := by
      simp only [Matrix.trace,Matrix.diag_apply,mul_diagonal,Mutual.finiteJoint,
        Matrix.reindex_apply,Matrix.submatrix_apply,reduction_diag]
      simpa only [F,e,Equiv.apply_symm_apply,UniqueCFT.Entropy.weight] using
        (e.symm.sum_comp (fun p => UniqueCFT.Entropy.weight μ p * F p))
    _ = _ := integral_table μ F

private theorem diagonal_bound {D : Finset ι} {f : UniqueCFT.Entropy.Pattern D → ℝ}
    (hf : ∀ p, f p ∈ Set.Icc (0:ℝ) 1) : ‖diagonal f‖ ≤ 1 := by
  rw [l2_opNorm_diagonal,pi_norm_le_iff_of_nonneg zero_le_one]
  intro p
  rw [Real.norm_eq_abs,abs_of_nonneg (hf p).1]
  exact (hf p).2

/-- The quantum information bound controls the covariance of every
pair of unit-range tests of the two finite digit tables. -/
theorem covariance_of_cost (hd : Disjoint s t) (hu : s ∪ t ⊆ U)
    {ε : ℝ} (hε : 0 ≤ ε) (hI : Mutual.info (Mutual.finiteJoint μ U hd) ≤ ε^2/27)
    (f : UniqueCFT.Entropy.Pattern s → ℝ) (g : UniqueCFT.Entropy.Pattern t → ℝ)
    (hf : ∀ p, f p ∈ Set.Icc (0:ℝ) 1) (hg : ∀ p, g p ∈ Set.Icc (0:ℝ) 1) :
    |(∫ ω, f (readPattern s ω)*g (readPattern t ω) ∂μ.toMeasure) -
        (∫ ω, f (readPattern s ω) ∂μ.toMeasure) * (∫ ω, g (readPattern t ω) ∂μ.toMeasure)| ≤ ε := by
  rw [← matrix_read μ hd hu f g]
  exact real_of_information _ (Mutual.finiteJoint_posSemidef μ U hd)
    (Mutual.trace_finiteJoint μ U hd) hε hI _ _ (diagonal_bound hf) (diagonal_bound hg)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Reading
end
