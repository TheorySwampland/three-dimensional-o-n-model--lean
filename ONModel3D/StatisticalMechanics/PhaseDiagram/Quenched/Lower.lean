module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched.MeanLower
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched.ChartLower

/-! Lower bound for the pressure from any stationary Gibbs reference.
The comparison box exhausts the torus before the conditioning window grows.
See continuity/quenched.md, lines 29–33 and continuity/marginal.md, line 42. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

open Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace Quenched

namespace Perturbation

variable {N : ℕ+} (P : Perturbation N) {β s x B b z : ℝ} {k : ℕ}
  {ν : ProbabilityMeasure (SpinConfiguration N)} {Λ : Finset Site}

def removalCost (B : ℝ) (Λ : Finset Site) :=
  2 * B * (Λ.card : ℝ) * (∑ j, P.c j) +
    2 * B * ((neighborhood Λ).card ^ 2 : ℕ) * (∑ j, P.c j)^2

theorem quotient_lower (ht : IsTranslationInvariant ν) (hg : IsGibbsState β ν)
    (hΛ : (0 : Site) ∈ Λ)
    (hp : Set.InjOn (dyadicProjection k) (neighborhood (box (chartRadius k + 1)) : Set Site))
    (hs : Valid s P.c) (hs' : 0 < s) (hs1 : s ≤ 1)
    (hB : 0 ≤ B) (hlin : ∀ v, |P.linear x v| ≤ B) (hmark : ∀ j v, |P.mark j v| ≤ B) :
    ((box (chartRadius k + 1)).card : ℝ) / Fintype.card (DyadicTorus k) *
        (P.localValue β x Λ ν - s * P.removalCost B Λ) -
      seamCost β B k / (s * Fintype.card (DyadicTorus k)) ≤
        P.quotient β (dyadicProjection k) s x := by
  have hl := P.mean_lower ht hg hΛ (hp.mono (subset_neighborhood _)) hs hB hlin hmark
  have hu := P.chart_lower hg k hp hs hs1 hB hlin hmark
  refine chart_div_le ?_ hs' (by exact_mod_cast Fintype.card_pos)
  refine hl.trans (le_trans (le_of_eq ?_) hu)
  exact Finset.sum_congr (by ext; simp) fun _ _ => rfl

theorem eventually_lt_quotient (ht : IsTranslationInvariant ν) (hg : IsGibbsState β ν)
    (hu : Tendsto (fun a => P.localValue β x (box a) ν) atTop (𝓝 z)) (hb : b < z) :
    ∀ᶠ n in atTop, b < P.quotient β (dyadicProjection (outer n)) (rate n) x := by
  obtain ⟨a,ha⟩ := (hu.eventually (lt_mem_nhds hb)).exists
  obtain ⟨B,hB,hlin,hmark⟩ := P.exists_bounds x
  have hs := (tendsto_nhdsWithin_iff.mp tendsto_rate).1
  have hl := (tendsto_chart_density.mul
    ((hs.mul_const (P.removalCost B (box a))).const_sub (P.localValue β x (box a) ν))).sub
    (tendsto_seamCost β hB)
  rw [zero_mul,sub_zero,one_mul,sub_zero] at hl
  have hz : (0 : Site) ∈ box a := by simp [Pressure.box_mem_iff]
  filter_upwards [P.eventually_valid_rate,tendsto_outer.eventually eventually_injOn_chart,
    hs.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1)),
    hl.eventually (lt_mem_nhds ha)] with n hv hp hn h
  exact h.trans_le (P.quotient_lower ht hg hz hp hv (rate_pos n) hn.le hB hlin hmark)

end Perturbation

end Quenched

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
end
