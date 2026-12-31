module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Branch.Position
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Branch.Contact

/-! For each required proper subcell, subtract the distance to the
earlier position from one current unit and take the positive part.
The difference can increase only on an edge entering that unit.
Count all such edges of the forest with their grid multiplicity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter

open Finset
open scoped Classical

open Shield.Lattice (Space)

variable {X M : Type} {R : Register X} {F : Forest M} {a : ℕ → ℕ} {L D : ℕ}
    {H : Position R F} {A : Length F a L} {V : ℕ → Finset X}

def interior (R : Register X) (V : ℕ → Finset X) (j : ℕ) :=
  (R.old j ∩ V j) \ R.stops j

structure Margin (H : Position R F) (A : Length F a L) (V : ℕ → Finset X) (D : ℕ) where
  grid : ℕ → Mesh X
  size : ∀ j, (grid j).Capacity D
  covers : ∀ j i, i ∈ interior R V j → i ∈ (grid j).cells
  near : ∀ j i, i ∈ interior R V j → ∀ m, H.cell j m = i →
    A.scale j + dist (F.pos m) ((grid j).center i) ≤ (grid j).radius
  far : ∀ j i, i ∈ interior R V j → ∀ m, H.cell j m = i →
    ∀ e, F.birth e < j → e ∉ F.event → A.scale j ≤ dist (F.pos e) (F.pos m)

namespace Margin

variable (h : Margin H A V D)

private theorem price (j : ℕ) (z : X → Space)
    (hz : ∀ i ∈ interior R V j,
      A.scale j + dist (z i) ((h.grid j).center i) ≤ (h.grid j).radius) (m : M) :
    (∑ i ∈ interior R V j, if dist (F.pos m) (z i) < A.scale j then F.length m else 0)
      ≤ (D:ℝ) * F.length m := by
  have hs : (interior R V j).filter (fun i => dist (F.pos m) (z i) < A.scale j) ⊆
      (h.grid j).ball (F.pos m) := by
    intro i hi
    obtain ⟨hi,hd⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨h.covers j i hi,(dist_triangle _ (z i) _).trans
      ((add_le_add hd.le le_rfl).trans (hz i hi))⟩
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr ((card_le_card hs).trans ((h.grid j).ball_bound (h.size j) _))) dist_nonneg

include h in
theorem layer (j : ℕ) : ((interior R V j).card:ℝ) ≤ D * A.debt j := by
  have hx (i : X) : ∃ z : Space, i ∈ interior R V j →
      A.scale j + dist z ((h.grid j).center i) ≤ (h.grid j).radius ∧
      A.scale j ≤ ∑ m ∈ F.past j, if dist (F.pos m) z < A.scale j then F.length m else 0 := by
    by_cases hi : i ∈ interior R V j
    · obtain ⟨m,hm,he⟩ := H.old j i (mem_inter.mp (mem_sdiff.mp hi).1).1
      exact ⟨F.pos m,fun _ => ⟨h.near j i hi m he,
        F.visit _ _ j (h.far j i hi m he) m hm rfl⟩⟩
    exact ⟨0,fun ha => (hi ha).elim⟩
  choose z hz using hx
  have hl := sum_le_sum (s := interior R V j) fun i hi => (hz i hi).2
  rw [sum_const,nsmul_eq_mul,sum_comm] at hl
  have hu := sum_le_sum (s := F.past j)
    fun m _ => h.price j z (fun i hi => (hz i hi).1) m
  rw [← mul_sum] at hu
  rw [Length.debt,← mul_div_assoc,le_div_iff₀ (A.positive j)]
  exact hl.trans hu

include h in
theorem count (n : ℕ) :
    ∑ j ∈ range n, (R.old j ∩ V j).card ≤ (D*L^2 + L) * ∑ j ∈ range n, a j := by
  have ha : ∑ j ∈ range n, (interior R V j).card ≤ D*L^2 * ∑ j ∈ range n, a j := by
    have hh := sum_le_sum (s := range n) (fun j _ => h.layer j)
    rw [← mul_sum] at hh
    have ht := hh.trans (mul_le_mul_of_nonneg_left (A.sum n) (Nat.cast_nonneg D))
    rw [← mul_assoc] at ht
    exact_mod_cast ht
  rw [add_mul]
  refine le_trans ?_ (add_le_add ha ((H.boundary n).trans (A.count_past n)))
  rw [← sum_add_distrib]
  refine sum_le_sum fun j _ => (card_le_card ?_).trans (card_union_le _ _)
  intro i hi
  by_cases hs : i ∈ R.stops j
  · exact mem_union_right _ (mem_inter.mpr ⟨(mem_inter.mp hi).1,hs⟩)
  exact mem_union_left _ (mem_sdiff.mpr ⟨hi,hs⟩)

end Margin

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
