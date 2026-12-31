module

public import ONModel3D.StatisticalMechanics.Cylinder.Cone.Coefficient
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Tactic

/-! Evaluate the logarithm at the imaginary argument. The geometric
tail begins at order three for a centered reading without a symmetry
assumption. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Cone

open MeasureTheory ProbabilityTheory Metric
open Complex (I)

variable {f L : ℂ → ℂ} {R K : ℝ}

private def term (L : ℂ → ℂ) (n : ℕ) :=
  (n.factorial : ℂ)⁻¹ * (I ^ n * iteratedDeriv n L 0)

private theorem term_bound (h : Branch f L R K) (n : ℕ) :
    ‖term L n‖ ≤ 2*K * (2/R)^n := by
  have hr := h.radius
  have hfact : (0:ℝ) < n.factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
  rw [term, norm_mul, norm_inv, Complex.norm_natCast, norm_mul, norm_pow, Complex.norm_I,
    one_pow, one_mul]
  refine (mul_le_mul_of_nonneg_left (h.cauchy n) (inv_nonneg.mpr hfact.le)).trans_eq ?_
  rw [div_pow, div_pow]
  field_simp

private theorem tail_bound (h : Branch f L R K) (hr : 4 ≤ R) :
    ‖L I - ∑ n ∈ Finset.range 3, term L n‖ ≤ 4*K * (2/R)^3 := by
  have hK := h.cost
  have hR := h.radius
  have hz : I ∈ ball (0:ℂ) R :=
    mem_ball_zero_iff.mpr (by rw [Complex.norm_I]; linarith only [hr])
  have hs : HasSum (term L) (L I) := by
    refine (Complex.hasSum_taylorSeries_on_ball h.analytic hz).congr_fun fun n => ?_
    rw [term, smul_eq_mul, smul_eq_mul, sub_zero]
  have ht : HasSum (fun j => term L (j+3)) (L I - ∑ n ∈ Finset.range 3, term L n) :=
    (hasSum_nat_add_iff (f := term L) 3).mpr (by simpa only [sub_add_cancel] using hs)
  have hq : 0 ≤ 2/R := by positivity
  have hq' : 2/R ≤ 1/2 := by rw [div_le_iff₀ hR]; linarith only [hr]
  have hg := (hasSum_geometric_of_lt_one hq (by linarith only [hq'])).mul_left (2*K * (2/R)^3)
  refine (ht.norm_le_of_bounded hg (fun n => (term_bound h (n+3)).trans_eq ?_)).trans ?_
  · rw [add_comm n, pow_add, ← mul_assoc (2*K)]
  have hi : (1 - 2/R)⁻¹ ≤ 2 := by
    rw [inv_eq_one_div, div_le_iff₀ (by linarith only [hq'] : 0 < 1 - 2/R)]
    linarith only [hq']
  exact (mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ 2*K * (2/R)^3)).trans_eq (by ring)

variable {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω]
  [OpensMeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ}

theorem taylor (h : Disk (complexMGF X μ) R K) (hr : 4 ≤ R)
    (hX : Continuous X) (hm : (∫ ω, X ω ∂μ) = 0) :
    ∃ e : ℂ, ‖e‖ ≤ 4*K * (2/R)^3 ∧
      (∫ ω, Complex.exp (I * X ω) ∂μ) =
        Complex.exp (-((∫ ω, X ω^2 ∂μ : ℝ) : ℂ)/2 + e) := by
  obtain ⟨L, hL⟩ := h.branch
  have hs : (∑ n ∈ Finset.range 3, term L n) = -((∫ ω, X ω^2 ∂μ : ℝ) : ℂ)/2 := by
    norm_num [Finset.sum_range_succ, term, Nat.factorial, hL.zero,
      hL.first hX hm, hL.second hX hm, Complex.I_sq]
    ring
  refine ⟨_, tail_bound hL hr, ?_⟩
  rw [hs, add_sub_cancel]
  exact hL.exp I (mem_ball_zero_iff.mpr (by rw [Complex.norm_I]; linarith only [hr]))

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Cone
end
