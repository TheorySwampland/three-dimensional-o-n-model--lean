module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Weak.Sum.Slice
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Weak.Rank.Sum

/-! A common threshold for both tangential ranks and the merge budget. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Weak

open Filter
variable {X : ℝ}

theorem size_at (n₀ : ℕ) (hx : 1 < X) (ha : 15 ≤ X^slack) (hb : (n₀:ℝ) ≤ X^slack) :
    ∃ n ≥ n₀, Size n X := by
  let n := ⌈2*X^slack⌉₊
  have hn : 2*X^slack ≤ (n:ℝ) := Nat.le_ceil _
  refine ⟨n,?_,?_,hx,hn,?_⟩
  · exact_mod_cast (show (n₀:ℝ) ≤ n by linarith)
  · exact_mod_cast (show (15:ℝ) ≤ n by linarith)
  have hu : (n:ℝ) < 2*X^slack + 1 := Nat.ceil_lt_add_one (by positivity)
  rw [two_mul,Real.rpow_add (zero_lt_one.trans hx)]
  nlinarith

theorem threshold (n₀ : ℕ) : ∃ N₀ : ℕ, ∀ X : ℝ, N₀ ≤ X →
    2 ≤ close X ∧ 4*close X < far X ∧ ∃ n ≥ n₀, Size n X := by
  obtain ⟨N,hN⟩ := Geometry.threshold 0 0
  obtain ⟨v,hv⟩ := eventually_atTop.mp ((tendsto_rpow_atTop slack_pos).eventually
    (eventually_ge_atTop (max 15 (n₀:ℝ))))
  refine ⟨max N (max 2 ⌈v⌉₊),fun X hx => ?_⟩
  push_cast at hx
  obtain ⟨hn,hx⟩ := max_le_iff.mp hx
  obtain ⟨hx,hv'⟩ := max_le_iff.mp hx
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp (hv X ((Nat.le_ceil _).trans hv'))
  have he : 1 < X := by linarith
  exact ⟨(show (2:ℝ) ≤ 15 by norm_num).trans (h₁.trans
      (Real.rpow_le_rpow_of_exponent_le he.le (by norm_num [slack,baseExponent]))),
    (hN X hn).separated,size_at n₀ he h₁ h₂⟩

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Weak
end
