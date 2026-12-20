module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched.WindowScore
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched.SeamLimit
import Mathlib.Tactic.Ring

/-! The lower comparison of continuity/quenched.md, lines 29–33.
The seam cost is independent of the marks and therefore enters the
averaged bound only once. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched

open MeasureTheory
open scoped Classical

theorem chart_div_le {s u V D p E m : ℝ} (h : s * u * V - u * s ^ 2 * D ≤ p + E)
    (hs : 0 < s) (hm : 0 < m) :
    (u / m) * (V - s * D) - E / (s * m) ≤ p / (s * m) := by
  rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ (mul_pos hs hm)]
  refine le_trans (le_of_eq ?_) h
  rw [mul_right_comm, mul_comm s m, ← mul_assoc (u / m), div_mul_cancel₀ _ hm.ne']
  ring

namespace Perturbation

variable {N : ℕ+} (P : Perturbation N) {β s x B : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}

theorem chart_lower (hg : IsGibbsState β ν) (k : ℕ)
    (hp : Set.InjOn (dyadicProjection k) (neighborhood (box (chartRadius k + 1)) : Set Site))
    (hs : Valid s P.c) (hs' : s ≤ 1) (hB : 0 ≤ B) (hlin : ∀ v, |P.linear x v| ≤ B)
    (hmark : ∀ j v, |P.mark j v| ≤ B) :
    (∑ ω : DyadicTorus k → Option (Fin 3), mass s P.c ω *
      Length.logTilt ν.toMeasure (P.windowScore (box (chartRadius k + 1)) s x
        (ω ∘ dyadicProjection k))) ≤ P.pressureChange β (dyadicProjection k) s x + seamCost β B k := by
  calc
    _ ≤ ∑ ω : DyadicTorus k → Option (Fin 3), mass s P.c ω *
        (Length.logTilt (torusLaw N β (dyadicProjection k)).toMeasure (P.score s x ω) +
          seamCost β B k) := by
      refine Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left ?_
        (mass_nonneg hs.nonneg hs.coeff hs.total ω)
      rw [seamCost, ← add_assoc]
      exact P.logTilt_window_le_torus hg (chartRadius k) (dyadicProjection k) hp hs.nonneg
        hs' hB hlin hmark ω
    _ = _ := by
      have hm : (∑ ω : DyadicTorus k → Option (Fin 3), mass s P.c ω) = 1 := by
        refine Eq.trans ?_ (sum_mass (DyadicTorus k) s P.c)
        exact Finset.sum_congr (by ext; simp) fun _ _ => rfl
      simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hm, one_mul, pressureChange]
      exact congrArg (· + seamCost β B k) (Finset.sum_congr (by ext; simp) fun _ _ => rfl)

end Perturbation
end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched
