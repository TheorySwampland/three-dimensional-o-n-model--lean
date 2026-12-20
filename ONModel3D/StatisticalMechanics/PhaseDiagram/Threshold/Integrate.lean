module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Threshold.Uniform
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Termwise integration in continuity/star.md, lines 20–28. Evaluating
the shifted series at the absolute value gives a continuous majorant. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Threshold

open MeasureTheory

theorem integral_shift {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
    [MeasurableSpace Ω] [BorelSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {n : ℕ} (hn : 0 < n) {t : ℝ} (ht : 0 ≤ t) {f g : Ω → ℝ}
    (hf : Continuous f) (hg : Continuous g)
    (hs : ∀ u : ℝ, HasSum (fun j : ℕ => coeff n j * u^j * part (n+2*j) t) (part n (t+u))) :
    HasSum (fun j : ℕ => coeff n j * part (n+2*j) t * ∫ x, f x * (g x)^j ∂μ)
      (∫ x, f x * part n (t+g x) ∂μ) := by
  let term (j : ℕ) (x : Ω) := f x * (coeff n j * (g x)^j * part (n+2*j) t)
  let bound (j : ℕ) (x : Ω) := |f x| * (coeff n j * |g x|^j * part (n+2*j) t)
  have hb (x : Ω) : HasSum (fun j => bound j x) (|f x| * part n (t + |g x|)) :=
    (hs |g x|).mul_left _
  have hi : HasSum (fun j => ∫ x, term j x ∂μ) (∫ x, f x * part n (t+g x) ∂μ) := by
    refine hasSum_integral_of_dominated_convergence bound
      (fun j => (hf.mul ((continuous_const.mul (hg.pow j)).mul continuous_const)).aestronglyMeasurable)
      (fun j => ae_of_all _ fun x => ?_) (ae_of_all _ fun x => (hb x).summable) ?_
      (ae_of_all _ fun x => (hs (g x)).mul_left _)
    · simp only [term, bound, Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (coeff_pos hn j),
        abs_of_pos (part_pos (Nat.add_pos_left hn (2*j)) ht)]
      exact le_rfl
    · simp_rw [fun x => (hb x).tsum_eq]
      have hc : Continuous (fun x => |f x| * part n (t + |g x|)) :=
        hf.abs.mul ((continuous_part hn).comp (continuous_const.add hg.abs))
      exact hc.integrable_of_hasCompactSupport (.of_compactSpace _)
  have he (j : ℕ) (x : Ω) : term j x = coeff n j * part (n+2*j) t * (f x * (g x)^j) := by
    unfold term
    ac_rfl
  simpa only [he, integral_const_mul] using hi

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Threshold
end
