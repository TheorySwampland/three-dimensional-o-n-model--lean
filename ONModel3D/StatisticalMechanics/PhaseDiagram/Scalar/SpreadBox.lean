module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.ContactShell
public import ONModel3D.StatisticalMechanics.Translation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Unions of disjoint boxes and the single-box estimate used at the leaves
of the construction in continuity/scalar-variance/path.md, lines 5–38. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar

open QuantumFieldTheory.SpinField.Critical (mem_box_norm contactWeight contactWeight_row)

def cells (r : ℕ) (C : Finset Site) : Finset Site := C.biUnion fun c => move c (box r)

def Separated (r : ℕ) (C : Finset Site) : Prop :=
  (C : Set Site).PairwiseDisjoint (fun c => move c (box r))

def spreadEnergy : ℝ := 242

theorem spreadEnergy_pos : 0 < spreadEnergy := by norm_num [spreadEnergy]

variable {r n : ℕ} {C D : Finset Site} {p c u : Site}

theorem mem_cell_iff : u ∈ move c (box r) ↔ dist u c ≤ (r : ℝ) := by
  rw [dist_eq_norm, ← mem_box_norm, ← mem_move c (u-c), add_comm c, sub_add_cancel]

theorem cells_card (h : Separated r C) : (cells r C).card = C.card * (2*r+1)^3 := by
  rw [cells, Finset.card_biUnion h]
  simp only [move, Finset.card_map, Pressure.box_card, Finset.sum_const, smul_eq_mul]

theorem cells_mono (r : ℕ) (h : C ⊆ D) : cells r C ⊆ cells r D :=
  Finset.biUnion_subset_biUnion_of_subset_left _ h

theorem cell_subset (hc : c ∈ C) : move c (box r) ⊆ cells r C :=
  fun _ hu => Finset.mem_biUnion.mpr ⟨c, hc, hu⟩

theorem center_mem_cells (r : ℕ) (hc : c ∈ C) : c ∈ cells r C :=
  cell_subset hc (mem_cell_iff.mpr (by simp))

theorem cells_union (r : ℕ) (C D : Finset Site) :
    cells r (C ∪ D) = cells r C ∪ cells r D := Finset.union_biUnion

/-- The residual term in the row bound pays for all higher levels of the tree. -/
structure SpreadAt (r n : ℕ) (p : Site) (C : Finset Site) : Prop where
  size : C.card = 2^n
  separated : Separated r C
  near : ∀ u ∈ cells r C, dist u p ≤ 2 * ((16:ℝ)^n * r)
  energy : ∀ u ∈ cells r C, (∑ v ∈ cells r C, (1 + dist u v)⁻¹) ≤
    (spreadEnergy - 8 * (1/2:ℝ)^n) * (r:ℝ)^2

theorem SpreadAt.subfamily (h : SpreadAt r n p C) (hD : D ⊆ C) (hu : u ∈ cells r D) :
    (∑ v ∈ cells r D, (1 + dist u v)⁻¹) ≤ spreadEnergy * (r:ℝ)^2 := by
  have hsub := cells_mono r hD
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ =>
    inv_nonneg.mpr (add_nonneg zero_le_one dist_nonneg))).trans
      ((h.energy u (hsub hu)).trans ?_)
  exact mul_le_mul_of_nonneg_right (sub_le_self _ (by positivity)) (sq_nonneg _)

theorem SpreadAt.leaf (hr : 1 ≤ r) (hc : dist p c ≤ (r : ℝ)) : SpreadAt r 0 p {c} := by
  have he : cells r {c} = move c (box r) := by simp [cells]
  refine ⟨by simp, ?_, ?_, ?_⟩
  · intro x hx y hy hxy
    exact (hxy ((Finset.mem_singleton.mp hx).trans (Finset.mem_singleton.mp hy).symm)).elim
  · rw [he, pow_zero, one_mul]
    intro v hv
    rw [two_mul]
    exact (dist_triangle_right v p c).trans (add_le_add (mem_cell_iff.mp hv) hc)
  · rw [he]
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
    rw [move, Finset.sum_map]
    change (∑ v ∈ box r, (1 + dist (c+y) (c+v))⁻¹) ≤ _
    simp only [dist_eq_norm, add_sub_add_left_eq_sub, pow_zero, mul_one]
    refine (contactWeight_row hy).trans ?_
    have h : 1 ≤ (r:ℝ) := by exact_mod_cast hr
    calc
      _ ≤ 26 * (3*(r:ℝ))^2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) _) (by norm_num)
      _ = (spreadEnergy - 8) * (r:ℝ)^2 := by unfold spreadEnergy; ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar
end
end
