module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade.Dyadic
import Mathlib.Tactic.NormNum

/-! Choose the exponent from the ratio alone. The lower bound on the length is fixed before this ratio or its associated sample is chosen. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Interval.Leg.MeasuredTrial.Dyadic

theorem bracket (B : ℝ) :
    ∃ n : ℕ, ((2:ℝ)^32)^n ≤ max 1 B ∧ max 1 B < ((2:ℝ)^32)^(n+1) :=
  exists_nat_pow_near (le_max_left _ _) (one_lt_pow₀ one_lt_two (by decide))

def index (B : ℝ) := (bracket B).choose

def length (n₀ : ℕ) := 32 * max 7 n₀

theorem locate {B : ℝ} {n₀ : ℕ} (hB : (2:ℝ)^length n₀ ≤ B) :
    let n := index B
    let T := (2:ℝ)^n
    n₀ ≤ n ∧ 100 ≤ T ∧ T^32 ≤ B ∧ B ≤ T^64 := by
  have hb : 1 ≤ B := (one_le_pow₀ one_le_two).trans hB
  have h : ((2:ℝ)^32)^index B ≤ max 1 B ∧ max 1 B < ((2:ℝ)^32)^(index B+1) :=
    (bracket B).choose_spec
  rw [max_eq_right hb,← pow_mul,← pow_mul] at h
  have hn : max 7 n₀ ≤ index B := by
    apply Nat.le_of_not_lt
    intro he
    exact (not_le_of_gt h.2)
      ((pow_le_pow_right₀ one_le_two (Nat.mul_le_mul_left 32 he)).trans hB)
  have h₇ := (le_max_left 7 n₀).trans hn
  refine ⟨(le_max_right ..).trans hn,
    (by norm_num : (100:ℝ) ≤ 2^7).trans (pow_le_pow_right₀ one_le_two h₇),?_,?_⟩
  · rw [← pow_mul,Nat.mul_comm]
    exact h.1
  rw [← pow_mul]
  exact h.2.le.trans (pow_le_pow_right₀ one_le_two (by omega))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Interval.Leg.MeasuredTrial.Dyadic
end
