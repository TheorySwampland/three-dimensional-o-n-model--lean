module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Diagram.Matching
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Cost of adding one vertex to a matching, nullcone/diagram.md (8).
For a table of `m` marks we will take `V` to be the `2 * m` seats and `r = 2 * √m`. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Diagram

open Finset

variable {ι : Type} [LinearOrder ι] {V S : Finset ι} {u v : ι}
  {W : ι → ι → ℝ} {H : ι → ℝ} {r K : ℝ}

/-- Parameters in the range of interpolation. -/
structure Range (W : ι → ι → ℝ) (H : ι → ℝ) (V : Finset ι) (r K : ℝ) : Prop where
  symm : ∀ a b, W a b = W b a
  edge : ∀ a ∈ V, ∀ b ∈ V, 0 ≤ W a b ∧ W a b ≤ 1
  field : ∀ a ∈ V, 2 * r ≤ H a ∧ H a ≤ K * r
  size : 2 * (V.card : ℝ) ≤ r ^ 2
  pos : 0 < r
  large : 1 ≤ K

/-- The ratio after inserting one new vertex. -/
def ratio (W : ι → ι → ℝ) (H : ι → ℝ) (S : Finset ι) (u : ι) : ℝ :=
  matching W H (insert u S) / matching W H S

theorem ratio_step (hW : ∀ a b, W a b = W b a) (hu : u ∉ S) (hp : 0 < matching W H S) :
    ratio W H S u = H u - ∑ a ∈ S, W u a / ratio W H (S.erase a) a := by
  rw [ratio, matching_insert hW H hu, sub_div, mul_div_cancel_right₀ _ hp.ne', sum_div]
  refine congrArg _ (sum_congr rfl fun a ha => ?_)
  rw [ratio, insert_erase ha, div_div_eq_mul_div]

namespace Range

variable (h : Range W H V r K)
include h

omit [LinearOrder ι] in
theorem card (hS : S ⊆ V) : 2 * (S.card : ℝ) ≤ r ^ 2 :=
  (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card hS)) zero_le_two).trans h.size

theorem bounds (hS : S ⊆ V) : 0 < matching W H S ∧
    ∀ u ∈ V, u ∉ S → r ≤ ratio W H S u ∧ ratio W H S u ≤ K * r := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    have hr := h.pos
    have hp : 0 < matching W H S := by
      rcases S.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
      · rw [matching_empty]; exact one_pos
      obtain ⟨h1, h2⟩ := ih (S.erase a) (erase_ssubset ha) ((erase_subset _ _).trans hS)
      have h3 := hr.trans_le (h2 a (hS ha) (notMem_erase _ _)).1
      rwa [ratio, insert_erase ha, lt_div_iff₀ h1, zero_mul] at h3
    refine ⟨hp, fun u hu hn => ?_⟩
    let F a := W u a / ratio W H (S.erase a) a
    have ht (a) (ha : a ∈ S) : 0 ≤ F a ∧ F a ≤ 1 / r := by
      have h1 := (ih (S.erase a) (erase_ssubset ha) ((erase_subset _ _).trans hS)).2
      have h2 := (h1 a (hS ha) (notMem_erase _ _)).1
      have h3 := h.edge u hu a (hS ha)
      exact ⟨div_nonneg h3.1 (hr.le.trans h2), div_le_div₀ zero_le_one h3.2 hr h2⟩
    have h0 := sum_nonneg fun a ha => (ht a ha).1
    have h1 : ∑ a ∈ S, F a ≤ r := by
      refine (sum_le_card_nsmul _ _ _ fun a ha => (ht a ha).2).trans ?_
      rw [nsmul_eq_mul, mul_one_div, div_le_iff₀ hr]
      nlinarith [h.card hS]
    rw [ratio_step h.symm hn hp]
    change r ≤ H u - ∑ a ∈ S, F a ∧ H u - ∑ a ∈ S, F a ≤ K * r
    obtain ⟨h2, h3⟩ := h.field u hu
    constructor <;> linarith

theorem positive (hS : S ⊆ V) : 0 < matching W H S := (h.bounds hS).1

theorem cost (hS : S ⊆ V) (hu : u ∈ V) (hn : u ∉ S) :
    r ≤ ratio W H S u ∧ ratio W H S u ≤ K * r := (h.bounds hS).2 u hu hn

theorem extend (hS : S ⊆ V) (u : ι) :
    matching W H (insert u S) = ratio W H S u * matching W H S :=
  (div_mul_cancel₀ _ (h.positive hS).ne').symm

theorem product_bounds (hS : S ⊆ V) :
    r ^ S.card ≤ matching W H S ∧ matching W H S ≤ (K * r) ^ S.card := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert u S hu ih =>
    obtain ⟨hv, hs⟩ := insert_subset_iff.mp hS
    obtain ⟨h1, h2⟩ := ih hs
    obtain ⟨h3, h4⟩ := h.cost hs hv hu
    rw [h.extend hs, card_insert_of_notMem hu, pow_succ', pow_succ']
    exact ⟨mul_le_mul h3 h1 (pow_nonneg h.pos.le _) (h.pos.le.trans h3),
      mul_le_mul h4 h2 (h.positive hs).le ((h.pos.le.trans h3).trans h4)⟩

end Range

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Diagram
end
