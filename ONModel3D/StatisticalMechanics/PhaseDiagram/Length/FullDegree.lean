module

public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Topology.Algebra.Polynomial

/-! Exact degree in continuity/sphere.md, line 80. A normalized polynomial
of lower degree would be orthogonal to itself, although its square is
strictly positive in a left neighborhood of one. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Length

open MeasureTheory Set

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

theorem natDegree_eq_of_orthogonal (hs : ∀ᵐ x ∂μ, x ∈ Icc (-1 : ℝ) 1)
    (hp : ∀ a b : ℝ, -1 ≤ a → a < b → b ≤ 1 → 0 < μ (Ioo a b))
    {P : Polynomial ℝ} {l : ℕ} (hn : P.natDegree ≤ l) (h1 : P.eval 1 = 1)
    (ho : ∀ Q : Polynomial ℝ, Q.natDegree < l → (∫ x, P.eval x * Q.eval x ∂μ) = 0) :
    P.natDegree = l := by
  refine hn.eq_or_lt.resolve_right fun hlt => ?_
  let f (x : ℝ) := P.eval x * P.eval x
  have hc : Continuous f := P.continuous.mul P.continuous
  have hi : IntegrableOn f (Icc (-1 : ℝ) 1) μ := hc.integrableOn_Icc
  rw [IntegrableOn,Measure.restrict_eq_self_of_ae_mem hs] at hi
  have hpos : 0 < ∫ x, f x ∂μ := by
    apply (integral_pos_iff_support_of_nonneg (fun x => mul_self_nonneg (P.eval x)) hi).mpr
    have hmem : 1 ∈ Function.support f := by simp [Function.mem_support,f,h1]
    obtain ⟨a,b,hab,hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hc.isOpen_support.mem_nhds hmem)
    have ha : max (-1 : ℝ) a < 1 := max_lt (by norm_num) hab.1
    exact (hp _ _ (le_max_left _ _) ha le_rfl).trans_le
      (measure_mono ((Ioo_subset_Ioo (le_max_right _ _) hab.2.le).trans hsub))
  exact hpos.ne' (ho P hlt)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Length
