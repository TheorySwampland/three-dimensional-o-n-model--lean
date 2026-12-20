module

public import ONModel3D.StatisticalMechanics.CenterKernel.Path
public import ONModel3D.StatisticalMechanics.CenterKernel.Good
public import ONModel3D.StatisticalMechanics.CenterKernel.Long
public import ONModel3D.StatisticalMechanics.CenterKernel.Intervals
import ONModel3D.StatisticalMechanics.CenterKernel.Scale
import Mathlib.Tactic.Linarith

/-! Every sufficiently long subinterval on the same event. The prediction
errors on a subinterval use only its internal adjacent pairs. See
center-kernel/rigid.md (2) and latent.md, line 63. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.CenterKernel

open Filter
open scoped Topology

open MeasureTheory PhaseDiagram

variable {N : ℕ+} {δ : ℝ} {a b j j₀ : ℕ}

namespace Comparison

variable (c : Comparison N)

theorem errors_mono {u v : ℕ} (ha : a ≤ u) (hb : v ≤ b) (σ τ : SpinConfiguration N) :
    c.errors u v σ τ ≤ c.errors a b σ τ := by
  refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico ha hb) ?_
  exact fun i _ _ => add_nonneg (c.loss_nonneg i _) (c.loss_nonneg i _)

end Comparison

theorem good_separated {β ε : ℝ} (hβ : 0 < β) (hd : 0 < δ) (he : 0 < ε) :
    ∀ᶠ L : ℕ in atTop, ∀ c : Comparison N, c.β = β → c.L = L →
      ∀ a b : ℕ, 1 ≤ a → b+1 ≤ L →
      ∀ d : ℝ, d ≤ δ^4 * ε / (128*β) → ∀ σ τ, c.good a b δ σ τ →
        c.separated a b ε d σ τ := by
  filter_upwards [eventually_long hd hβ he, eventually_scale hd] with L hL hs c hc hl a b
    ha hb d hd' σ τ hg u v hu huv hv hn
  subst L β
  have hp : 0 ≤ Real.log (2*(c.L:ℝ)) := Real.log_nonneg (by linarith only [hs.1])
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hd'
    (Nat.cast_nonneg _)) hp).trans (hL.2 _ _ hn ?_)
  refine c.path_bound hβ (ha.trans hu) huv (Nat.succ_le_succ hv |>.trans hb)
    σ τ hd hL.1 (fun j hj => c.good_gap hg (Finset.Icc_subset_Icc hu hv hj)) ?_
  exact (c.errors_mono hu hv σ τ).trans hg.2.2

end QFTModel.ONModel3D.StatisticalMechanics.CenterKernel
end
