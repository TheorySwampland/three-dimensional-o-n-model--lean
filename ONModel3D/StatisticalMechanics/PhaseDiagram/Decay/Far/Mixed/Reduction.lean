module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Mixed.Space.Bounds

/-! It remains to replace an averaged double label by smoothed squares in a
bounded trigonometric and magnetic test. The path comparison transfers this
replacement to the required quadratic coefficient. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Mixed

open Filter Finset MeasureTheory
open Duration (Window window windowed continuous_window)
open Threshold (BoundaryState)
open scoped Topology ComplexConjugate

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)} {β : ℝ}
open Constant (hard soft)
open Ratio (relative relative_pos)
open Combine (IsShell)
open Backward (Paired)

/-- The bounded tests use a fixed pair of parameters. The relative width
of smoothing may depend on them and on the fixed core separation. -/
def TestedClose (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (C : ℝ) : Prop :=
  ∀ Q : ℕ, 1 ≤ Q → ∀ s t ε : ℝ, 0 < s → 0 < t → 0 < ε →
    ∀ U, IsCore i j ν (1 / 16) (1 / 8) C Q U → ∃ k : ℕ,
      Paired i j ν fun m n => ∀ W, IsShell i j ν (1 / 16) (1 / 8) C (2 ^ n) W →
        |tested i j ν (U m) W (2 ^ m) s t (hard i j m (relative i j ν m)) -
          tested i j ν (U m) W (2 ^ m) s t (soft i j m (1000 * 2 ^ k))| ≤ ε

theorem second_of_tested (hN : 2 ≤ N.val) (h : BoundaryState β ν) (hij : i ≠ j)
    (hq : Combine.Quadratic ν) (hs : Selected i j ν) {C : ℝ} (hc : TestedClose i j ν C) :
    Second i j ν (1 / 16) (1 / 8) C := by
  intro ε hε
  set e := min (1 / 2) (ε / 52) with he
  have he0 : 0 < e := lt_min (by norm_num) (by positivity)
  have he1 : e ≤ 1 / 2 := min_le_left _ _
  have he2 : e ≤ ε / 52 := min_le_right _ _
  obtain ⟨Q₁, hsoft⟩ := soft_paired hN h hij hq C he0 he1
  obtain ⟨Q₂, hall⟩ := bounds_paired hN h hij hq hs C
  refine ⟨Q₁ + Q₂ + 1, fun Q hQ U hU => ?_⟩
  obtain ⟨K, hK, hb⟩ := hall Q (by omega)
  obtain ⟨s, t, hs, ht, hcomp⟩ := compare h hij hK he0
  obtain ⟨k, hk⟩ := hc Q (by omega) s t e hs ht he0 U hU
  obtain ⟨δ, hδ, κ, hκ, M, m₀, hpair⟩ := ((hb U hU).and (hsoft Q (by omega) U hU k)).and hk
  refine ⟨δ, hδ, κ, hκ, M, m₀, fun m hm n hn hst hr W hW => ?_⟩
  obtain ⟨⟨hB, hlo⟩, htest⟩ := hpair m hm n hn hst hr
  have hu := relative_pos h hij m
  have hclose := hcomp m (1000 * 2 ^ k) _ _ _ _ hu (by positivity) (hB W hW _) (htest W hW)
  have h1 := (hlo W hW).trans hclose
  rw [hard_exact h hij m hu, mul_comm, show ((4 : ℕ).choose 2 : ℝ) = 6 by norm_num [Nat.choose]]
  exact mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Mixed
end
