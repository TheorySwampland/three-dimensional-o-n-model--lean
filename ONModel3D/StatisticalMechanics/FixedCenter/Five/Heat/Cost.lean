module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Transport.Cost
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Positivity

/-! A displacement cost with bounded slope, before and after summing over sites. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Heat

open MeasureTheory Set Transport

open scoped NNReal

variable {c : ℝ → ℝ} {L : ℝ} {ι : Type} [Fintype ι]
local notation "E" => (ι → ℝ)

/-- The separable cost evaluated on a displacement. -/
def tableCost (c : ℝ → ℝ) (v : E) : ℝ := ∑ i, c (v i)

theorem tableCost_sub (c : ℝ → ℝ) (x y : E) : tableCost c (x - y) = cost c (x, y) := rfl

theorem convex_tableCost (hc : ConvexOn ℝ univ c) :
    ConvexOn ℝ univ (tableCost (ι := ι) c) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  simp only [tableCost, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => hc.2 (mem_univ (x i)) (mem_univ (y i)) ha hb hab

theorem lipschitz_tableCost {K : ℝ≥0} (h : LipschitzWith K c) :
    LipschitzWith (Fintype.card ι * K) (tableCost (ι := ι) c) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  simp only [tableCost, Real.dist_eq, ← Finset.sum_sub_distrib,
    NNReal.coe_mul, NNReal.coe_natCast, mul_assoc]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _i : ι, K * dist x y := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← Real.dist_eq]
      exact (h.dist_le_mul _ _).trans
        (mul_le_mul_of_nonneg_left (dist_le_pi_dist x y i) K.coe_nonneg)
    _ = _ := by simp

theorem lipschitz_cost (ι : Type) [Fintype ι] (h : ∃ K, LipschitzWith K c) :
    ∃ K, LipschitzWith K (cost (ι := ι) c) := by
  obtain ⟨K, hK⟩ := h
  exact ⟨_, (lipschitz_tableCost hK).comp (LipschitzWith.prod_fst.sub LipschitzWith.prod_snd)⟩

/-- The smooth truncated displacement costs used for heat flow. -/
structure RegularCost (c : ℝ → ℝ) (L : ℝ) : Prop extends Smooth c where
  zero : c 0 = 0
  stationary : deriv c 0 = 0
  curvature : ∀ t, deriv (deriv c) t ≤ 1
  bound : ∀ t, |deriv c t| ≤ L

namespace RegularCost

theorem nonneg_bound (h : RegularCost c L) : 0 ≤ L :=
  (abs_nonneg _).trans (h.bound 0)

theorem lipschitz (h : RegularCost c L) : LipschitzWith L.toNNReal c := by
  refine lipschitzWith_of_nnNorm_deriv_le (h.contDiff.differentiable (by decide)) fun x => ?_
  change ‖deriv c x‖ ≤ (L.toNNReal : ℝ)
  rw [Real.coe_toNNReal _ h.nonneg_bound, Real.norm_eq_abs]
  exact h.bound x

theorem lipschitz_cost (h : RegularCost c L) :
    ∃ K, LipschitzWith K (cost (ι := ι) c) :=
  Heat.lipschitz_cost ι ⟨_, h.lipschitz⟩

theorem convex (h : RegularCost c L) : ConvexOn ℝ univ c :=
  h.strictConvexOn.convexOn

omit [Fintype ι] in
theorem speed_mem (h : RegularCost c L) {u : E × E} (hu : u.2 ≤ u.1) :
    speed c u ∈ Icc 0 (fun _ => L) := by
  refine ⟨fun i => ?_, fun i => (le_abs_self _).trans (h.bound _)⟩
  change 0 ≤ deriv c (u.1 i - u.2 i)
  exact h.stationary.ge.trans (h.strictMono_deriv.monotone (sub_nonneg.mpr (hu i)))

theorem tableCost_zero (h : RegularCost c L) : tableCost c (0 : E) = 0 := by
  simp [tableCost, h.zero]

end RegularCost

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Heat
end
