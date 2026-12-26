module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Cost.Variance

/-! Reindex the forced diagonal and two-site amounts before inserting
the one-pair estimate. No independence of the prices is needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Cost

open Finset MeasureTheory LeeYang PhaseDiagram Moderate
open Chance (selected both force vacant)
open scoped Classical

variable {T : Type} [Fintype T] [DecidableEq T]
  {N : ℕ+} {a b : Fin N}

def forced (p : ℝ) (Q : (T → Bool) → T → T → ℝ) (i j : T) :=
  ∑ ω, coin p ω * (if ω i = false ∧ ω j = false then Q (both ω i j) i j else 0)

theorem forced_le {p : ℝ} (hp : 0 < p) (hp₁ : p ≤ 1/2)
    (Q : (T → Bool) → T → T → ℝ) (hQ : ∀ ω i j, 0 ≤ Q ω i j) :
    (∑ ω, coin p ω * ∑ i ∈ selected ω, ∑ j ∈ selected ω, Q ω i j) ≤
      4*p * (∑ i, forced p Q i i) + 4*p^2 * (∑ i, ∑ j ∈ univ.erase i, forced p Q i j) := by
  refine (Chance.pairs_le hp hp₁ Q hQ).trans_eq ?_
  unfold vacant
  rw [Chance.sum_rows p false (fun ω i => Q (force ω i) i i),
    Chance.sum_other p false (fun ω i j => Q (both ω i j) i j)]
  simp only [forced, and_self, Chance.both_self]

variable {Ω : Type} [TopologicalSpace Ω] [CompactSpace Ω]
  [MeasurableSpace Ω] [OpensMeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]
  {p C : ℝ}

theorem sampling (hp : 0 < p) (hp₁ : p ≤ 1/2) (hC : 0 ≤ C)
    {F : T → Ω → ℝ} (hF : ∀ i, Continuous (F i))
    (Q : (T → Bool) → T → T → ℝ) (hQ : ∀ ω i j, 0 ≤ Q ω i j)
    (hv : ∀ ω : T → Bool, variance ν F (selected ω) ≤
      C * ∑ i ∈ selected ω, ∑ j ∈ selected ω, Q ω i j) :
    p^2 * variance ν F univ ≤ C * (4*p * (∑ i, forced p Q i i) +
      4*p^2 * (∑ i, ∑ j ∈ univ.erase i, forced p Q i j)) := by
  refine (variance_selected ν hp hp₁ hF).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (forced_le hp hp₁ Q hQ) hC)
  rw [mul_sum]
  refine sum_le_sum fun ω _ => ?_
  rw [mul_left_comm C (coin p ω)]
  exact mul_le_mul_of_nonneg_left (hv ω) (Variance.coin_nonneg hp.le (by linarith) ω)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Cost
end
