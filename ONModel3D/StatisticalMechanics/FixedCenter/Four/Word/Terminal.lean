module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Word.Neighbor

/-! The terminal coupling shares the radius of every incident primary word. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Word

open PhaseDiagram Four.Stream
open Leaf (Side corner)

variable {N : ℕ+} {V E : Type} {G : Graph N V E}
variable {p : Bool} {i j : Side E} {s t K : ℝ} {x : Snapshot N V E}

theorem radius_same (h : same G p i j) (x : Snapshot N V E) :
    Velocity.radius G p true x i = Velocity.radius G p true x j := by
  cases p <;> simp only [same, Velocity.radius, Bool.false_eq_true, ite_false, ite_true] at h ⊢ <;>
    rw [h]

theorem rate_value (G : Graph N V E) (s : ℝ) (x : Snapshot N V E) (j : Side E) :
    rates G s (View.record G s x) (true, Leaf.k j) = G.amp x.1 true j * G.T x.1 s x.2 true j := by
  rw [View.rates_record, Rotation.amp_eq]
  rfl

variable [Fintype E] [DecidableEq V] [DecidableEq E]

theorem terminal_radius (hK : 1 ≤ K) (hq : Flow.Bounded K x.1)
    (hT : ∀ i, G.T x.1 s x.2 true i ≤ 2) (hj : j ∈ near G p i) :
    rates G s (View.record G s x) (true, Leaf.k j) ≤ 2 * K * divisor G p false t x i := by
  have h₀ := Velocity.radius_nonneg G p true x i
  have h₁ : Velocity.radius G p true x i ≤ divisor G p false t x i := le_max_left _ _
  have h₂ : Velocity.radius G (!p) true x j ≤ K :=
    (Velocity.radius_le G hq (!p) true j).trans (by split <;> [exact hK; exact le_rfl])
  have h₃ := mul_le_mul h₁ h₂ (Velocity.radius_nonneg G _ _ _ _) (h₀.trans h₁)
  rw [rate_value, ← Velocity.radius_mul G p x j, ← radius_same (mem_near.mp hj) x]
  refine (mul_le_mul h₃ (hT j) (norm_nonneg _) (mul_nonneg (h₀.trans h₁)
    (zero_le_one.trans hK))).trans_eq ?_
  ring

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Word
end
