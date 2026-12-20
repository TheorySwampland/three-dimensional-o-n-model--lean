module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.ProjectedMoment
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.ProjectedError
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.OverlapIntegral
import Mathlib.Tactic.Positivity

/-! Truncated response comparison in longitudinal-zero/sparse.md, lines 62–72.
The coarse cutoff supplies the fixed exponential bound. Only the trace cost
of the finer residual projection enters the vanishing term. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.Sparse

open MeasureTheory
open scoped InnerProductSpace

variable {a R t M : ℝ}

theorem rate_mem_of_intensity (ha : a ∈ Set.Ioo 0 1) (hR : 0 < R)
    (hlarge : 2 * intensity t a ≤ R^2) : t^2 / R^2 ∈ Set.Icc (0 : ℝ) 1 := by
  have hd : a * (1-a) ≤ 1 :=
    (mul_le_of_le_one_right ha.1.le (sub_le_self _ ha.1.le)).trans ha.2.le
  have hs : t^2 ≤ intensity t a :=
    (le_div_iff₀ (mul_pos ha.1 (sub_pos.mpr ha.2))).mpr (mul_le_of_le_one_right (sq_nonneg _) hd)
  refine ⟨by positivity, (div_le_one (by positivity : 0 < R^2)).mpr (hs.trans ?_)⟩
  exact (le_mul_of_one_le_left (intensity_nonneg ha _) (by norm_num : (1:ℝ) ≤ 2)).trans hlarge

variable {Ω I : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [SecondCountableTopology Ω]
  [MeasurableSpace Ω] [OpensMeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
  [Fintype I] [DecidableEq I] {u : Ω → EuclideanSpace ℝ I} {U : Ω → ℝ}
  {K P₀ P : EuclideanSpace ℝ I →ₗ[ℝ] EuclideanSpace ℝ I} {h : (I → Record) → ℝ}

theorem integral_projected_response_sq_le (hu : Continuous u) (hk : K.IsSymmetric)
    (hp : ∀ v, 0 ≤ ⟪v,K v⟫_ℝ)
    (hm : ∀ v, (∫ x, Real.exp ⟪v,u x⟫_ℝ ∂μ) ≤ Real.exp (⟪v,K v⟫_ℝ / 2))
    (h₀ : IsProjection P₀) (hP : IsProjection P) (hn : ∀ x, P (P₀ x) = P₀ x)
    (ha : a ∈ Set.Ioo 0 1) (hR : 0 < R) (hc : (Fintype.card I : ℝ) ≤ R^3)
    (hlarge : 2 * intensity t a ≤ R^2) (hcoord : ∀ x i, |u x i| ≤ R⁻¹)
    (hproj : ∀ x i, |P (u x) i| ≤ R⁻¹) (hM : 0 < M) (hi : Integrable U μ)
    (hU : ∀ x, |U x| ≤ M) (hU₀ : ∀ x, U x ≠ 0 → ‖P₀ (u x)‖ ≤ M)
    (hh : ∀ ω, |h ω| ≤ 1) (hs : (2 * intensity t a)^2 * cost K P₀ ≤ 1/2) :
    |∫ x, U x * (response (t^2 / R^2) a R h (u x) -
      response (t^2 / R^2) a R h (P (u x))) ∂μ|^2 ≤
      M^2 * Real.exp (intensity t a * M^2) *
        (Real.sqrt (Real.exp (1/2)) * Real.sqrt (2 * (Real.exp ((2 * intensity t a)^2 * cost K P) - 1)) +
          2 * (intensity t a)^2 / R *
            (Real.sqrt (Real.exp (1/2)) * Real.sqrt (2 * (Real.exp ((2 * intensity t a)^2 * cost K P) - 1)) +
              4 * Real.sqrt (Real.exp (1/2)))) := by
  have hv : Continuous (fun x => P (u x)) := P.continuous_of_finiteDimensional.comp hu
  have hs' : (2 * intensity t a)^2 * cost K P ≤ 1/2 :=
    (mul_le_mul_of_nonneg_left (cost_mono hk h₀ hP hn) (sq_nonneg _)).trans hs
  have hA := (overlap_sq_le μ hu hk hp hm h₀ hP hn _ hs).trans (Real.exp_le_exp.mpr hs)
  have hB := overlap_error_le μ hu hk hp hm hP _ hs'
  refine (integral_response_difference_sq_le μ hi hu hv
    (rate_mem_of_intensity ha hR hlarge) ha R hh).trans ?_
  refine integral_overlap_le (μ.prod μ)
    (integrable_response_overlap μ hi hu hv (t^2 / R^2) a R)
    (continuous_overlap (intensity t a) (P-P₀) hu) (continuous_overlap (intensity t a) (1-P) hu)
    (fun _ => (Real.exp_pos _).le) (by positivity) (by positivity) ?_ hA hB
  intro z
  exact abs_projected_overlap_le (u := u z.1) (v := u z.2) h₀ hP hn ha hR hc hlarge
    (hcoord z.1) (hcoord z.2) (hproj z.1) (hproj z.2) hM (hU z.1) (hU z.2) (hU₀ z.1) (hU₀ z.2)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.Sparse
end
