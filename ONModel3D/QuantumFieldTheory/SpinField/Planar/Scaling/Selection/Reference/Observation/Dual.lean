module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Observation.Moment
public import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic.Positivity

/-! Replace a finite family of local magnetic words by bounded readings
with an exact identity pairing against the exterior words. Each parity
sector can be treated separately. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Observation

open MeasureTheory Filter Finset
open NonGaussian.Pairing (IntegrableWords)
open scoped Topology

variable {I : Type*} {μ : FieldLaw 2} {u v : I → List (SpinTest 2)}

def matrix (μ : FieldLaw 2) (u v : I → List (SpinTest 2)) (ε : ℝ) : Matrix I I ℝ :=
  fun i j => moment μ (u i) (v j) ε

theorem continuous_matrix_of_words (h : IntegrableWords μ) (u v : I → List (SpinTest 2)) :
    Continuous (matrix μ u v) :=
  continuous_matrix fun i j => continuous_moment h (u i) (v j)

variable [Fintype I] [DecidableEq I] {ε : ℝ}

/-- No determinant lower bound is required away from parameter zero. -/
theorem invertible (h : IntegrableWords μ) (h0 : (matrix μ u v 0).det ≠ 0) :
    ∀ᶠ ε in 𝓝 (0:ℝ), IsUnit (matrix μ u v ε).det :=
  ((continuous_matrix_of_words h u v).matrix_det.continuousAt.eventually_ne h0).mono
    fun _ he => isUnit_iff_ne_zero.mpr he

/-- Fix the same positive sine parameter in all of a finite number of
charts, before the depth of a tuning experiment is specified. -/
theorem common {J : Type*} [Finite J] (h : IntegrableWords μ)
    (U V : J → I → List (SpinTest 2)) (h0 : ∀ j, (matrix μ (U j) (V j) 0).det ≠ 0)
    {δ : ℝ} (hd : 0 < δ) :
    ∃ ε, 0 < ε ∧ ε < δ ∧ ∀ j, IsUnit (matrix μ (U j) (V j) ε).det := by
  have he := eventually_all.mpr (fun j => invertible h (h0 j))
  have hg := ((gt_mem_nhds hd).and he).filter_mono
    (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0)
  have hp : ∀ᶠ ε in 𝓝[>] (0:ℝ), 0 < ε := self_mem_nhdsWithin
  exact (hp.and hg).exists

def dual (μ : FieldLaw 2) (u v : I → List (SpinTest 2)) (ε : ℝ) (j : I) (ω : Field 2) :=
  ∑ i, (matrix μ u v ε)⁻¹ i j * word ε (v i) ω

theorem continuous_dual (μ : FieldLaw 2) (u v : I → List (SpinTest 2)) (ε : ℝ) (j : I) :
    Continuous (dual μ u v ε j) :=
  continuous_finsetSum _ fun _ _ => continuous_const.mul (continuous_word _ _)

theorem reads (h : IntegrableWords μ) (hd : IsUnit (matrix μ u v ε).det) (i j : I) :
    (∫ ω, word 0 (u i) ω * dual μ u v ε j ω ∂μ.toMeasure) = if i = j then 1 else 0 := by
  let M := matrix μ u v ε
  have he (ω : Field 2) : word 0 (u i) ω * dual μ u v ε j ω =
      ∑ k, M⁻¹ k j * (word 0 (u i) ω * word ε (v k) ω) := by
    unfold dual
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
  simp only [he]
  rw [integral_finsetSum _ (fun k _ => (integrable_product h _ (v k) _).const_mul _)]
  simp only [integral_const_mul]
  have hk := congrArg (fun A : Matrix I I ℝ => A i j) (M.mul_nonsing_inv hd)
  simpa only [Matrix.mul_apply, Matrix.one_apply, mul_comm, M, matrix, moment] using hk

theorem dual_congr {ω ω' : Field 2} (he : ∀ i, ∀ f ∈ v i, ω f = ω' f) (j : I) :
    dual μ u v ε j ω = dual μ u v ε j ω' :=
  sum_congr rfl fun i _ => congrArg (_ * ·) (congr ε (he i))

theorem dual_parity {σ : ℝ} (hs : ∀ i, (-1:ℝ)^(v i).length = σ) (j : I) (ω : Field 2) :
    dual μ u v ε j (-ω) = σ * dual μ u v ε j ω := by
  unfold dual
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [parity, hs, mul_left_comm]

def bound (μ : FieldLaw 2) (u v : I → List (SpinTest 2)) (ε : ℝ) :=
  ∑ j, ∑ i, |(matrix μ u v ε)⁻¹ i j| * ε⁻¹ ^ (v i).length

theorem dual_bound (he : 0 < ε) (j : I) (ω : Field 2) :
    |dual μ u v ε j ω| ≤ bound μ u v ε := by
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_
    (single_le_sum (f := fun j => ∑ i, |(matrix μ u v ε)⁻¹ i j| * ε⁻¹ ^ (v i).length)
      (fun _ _ => by positivity) (mem_univ j)))
  refine sum_le_sum fun i _ => ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (bounded he (v i) ω) (abs_nonneg _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Observation
