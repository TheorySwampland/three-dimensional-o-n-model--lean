module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Match.Belt.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law.Animal.Definition

/-! A short rooted exploration from the outer tile shell avoids the central box. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Match

open Stress.Fixed.Construction Stress.Fixed.Construction.Mesh.Root
open scoped Classical

/-- Every visited site lies at distance at most eight times the number of distinct visits. -/
theorem rooted_distance {o : Site} {S : Finset Site} (h : Animal.Rooted o S) :
    ∀ x ∈ S, ‖x - o‖ ≤ 8 * (S.card : ℝ) := by
  induction h with
  | empty => simp
  | @insert v x S _ hv hd ih =>
    by_cases hx : x ∈ S
    · simpa only [Finset.insert_eq_of_mem hx] using ih
    intro y hy
    rw [Finset.card_insert_of_notMem hx, Nat.cast_add, Nat.cast_one]
    rcases Finset.mem_insert.mp hy with rfl | hy
    · have hv' : ‖v - o‖ ≤ 8 * (S.card : ℝ) := by
        rcases Finset.mem_insert.mp hv with rfl | hv
        · simp
        · exact ih _ hv
      linarith only [hd, hv', norm_sub_le_norm_sub_add_norm_sub y v o]
    · linarith only [ih _ hy]

theorem rooted_disjoint {n : ℕ} {o : Site} {S : Finset Site}
    (ho : o ∈ Block.shell n) (hc : S.card ≤ n) (h : Animal.Rooted o S) :
    Disjoint S (bad n) := by
  refine Finset.disjoint_left.mpr fun x hx hb => ?_
  have hOutside := (Finset.mem_sdiff.mp ho).2
  unfold Block.interior at hOutside
  rw [Critical.mem_box_norm, not_le] at hOutside
  have hNear := (rooted_distance h x hx).trans
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hc) (by norm_num : (0 : ℝ) ≤ 8))
  unfold bad at hb
  rw [Critical.mem_box_norm] at hb
  have ht := norm_le_norm_sub_add o x
  rw [norm_sub_rev o x] at ht
  push_cast at hb hOutside
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  linarith only [hOutside, hNear, hb, ht, hn]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Match
end
