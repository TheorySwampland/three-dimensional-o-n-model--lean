module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Cost.Sampling
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Cost.Kernel
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Price.Input
public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Sweep.Result

/-! The physical variance on all sites is paid by one forced endpoint
on the diagonal and two distinct forced endpoints off the diagonal. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Cost

open Finset MeasureTheory LeeYang PhaseDiagram Moderate
open Chance (selected both force vacant)
open scoped Classical

variable {T : Type} [Fintype T] [DecidableEq T]
  {N : ℕ+} {a b : Fin N}

variable {c d : Fin N} {H : Space N T → ℝ} {β h s t L p M C : ℝ}

open LayerBridge.Capacity (mean_const_mul)
open Variance (chance)

variable {hab : a ≠ b}

theorem Input.payment_nonneg (e : Input hab H c d h t C) (hH : Continuous H)
    (hh : 0 < h) (ht : 0 < t) (ω : T → Bool) (i j : T) :
    0 ≤ payment hab H c d h t ω i j := by
  let := Record.law_probability hH
  unfold payment
  split
  · exact (e.diag i).price_nonneg hh ht ω i i
  · rename_i hij
    exact (e.pair i j hij).price_nonneg hh ht ω i j

theorem Input.covariance_le (e : Input hab H c d h t C) (hH : Continuous H)
    (hp : 0 < p) (hp₁ : p ≤ 1/2) (hh : 0 < h) (ht : 0 < t) (hC : 0 < C) :
    p^2 * covariance H (square c) (square c) ≤
      C * (4*p * (∑ i, forced p (payment hab H c d h t) i i) +
        4*p^2 * (∑ i, ∑ j ∈ univ.erase i, forced p (payment hab H c d h t) i j)) := by
  let := Record.law_probability hH
  let F (i : T) (σ : Space N T) := (σ (.inr i)).val c ^ 2
  have hc (i : T) : Continuous (F i) := (Variance.continuous_coordinate
    (Sum.inr i : Vertex T) c).pow 2
  have hs : Continuous (square (N := N) (T := T) c) := continuous_finsetSum _ fun i _ => hc i
  rw [Moderate.Sweep.covariance_eq_mean hH hs]
  simp only [Record.mean_eq_integral]
  exact sampling (Record.law H) hp hp₁ hC.le hc _ (e.payment_nonneg hH hh ht) e.variance

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Cost
end
