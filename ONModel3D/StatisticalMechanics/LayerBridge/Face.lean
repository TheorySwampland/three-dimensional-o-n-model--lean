module

public import ONModel3D.StatisticalMechanics.Prism.Column
import Mathlib.Tactic.Ring

/-! Areas of parallel layers and the lateral rim in ising-ii/lateral.md,
lines 34–74 and os/vector/bridge.md, lines 97–115. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge

open LayerChain Prism PhaseDiagram.Pressure

theorem column_card {k : Fin 3} {B : Finset Site} (hB : ∀ x ∈ B, x k = 0) (t : ℤ) (m : ℕ) :
    (column k B t m).card = (m + 1) * B.card := by
  have hl (s : ℤ) : (level k B s).card = B.card := Finset.card_map _
  induction m with
  | zero => rw [column_zero, hl, zero_add, one_mul]
  | succ m ih =>
    rw [column_succ, Finset.card_union_of_disjoint (disjoint_last hB t m), ih, hl]
    exact (Nat.succ_mul (m + 1) B.card).symm

theorem face_card (k : Fin 3) (L : ℕ) : (face k L).card = (2 * L + 1)^2 := by
  have h := column_card (face_flat k L) (-(L : ℤ)) (2 * L)
  rw [column_face, box_card] at h
  apply Nat.mul_left_cancel (Nat.succ_pos (2 * L))
  exact h.symm.trans (pow_succ' (2 * L + 1) 2)

theorem face_mono (k : Fin 3) {l L : ℕ} (h : l ≤ L) : face k l ⊆ face k L := by
  intro x hx
  obtain ⟨hx, hk⟩ := Finset.mem_filter.mp hx
  refine Finset.mem_filter.mpr ⟨(box_mem_iff x L).mpr fun j => ?_, hk⟩
  have := (box_mem_iff x l).mp hx j
  omega

theorem rim_card (k : Fin 3) (L : ℕ) :
    ((face k (L + 1) \ face k L).card : ℝ) = 8 * ((L : ℝ) + 1) := by
  have h := face_mono k (Nat.le_succ L)
  rw [Finset.card_sdiff_of_subset h, Nat.cast_sub (Finset.card_le_card h), face_card, face_card]
  push_cast
  ring

theorem rim_card_le (k : Fin 3) (L : ℕ) :
    ((face k (L + 1) \ face k L).card : ℝ) ≤ 8 * ((L : ℝ) + 1) :=
  (rim_card k L).le

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge
