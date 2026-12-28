module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Info.Weight
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Surface
public import ONModel3D.StatisticalMechanics.Translation
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.ContactTile

/-!
# A single tree of block observations

A visited center lies within four steps of a marked block. Every new
mark is within four steps of its center. The root is marked initially,
and a step attaches its center within eight steps of the root or of an
earlier center.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Probe

open MeasureTheory Critical NonGaussian Filter
open Gap.Report (Test)

open StatisticalMechanics
open StatisticalMechanics.PhaseDiagram.Pressure (box_card)

def patch (v : Site) : Finset Site := move v (box 4)

theorem mem_patch {u v : Site} : u ∈ patch v ↔ ‖u-v‖ ≤ 4 := by
  have h := mem_move (Λ := box 4) v (u-v)
  rw [show v + (u-v) = u by abel, Critical.mem_box_norm] at h
  rw [patch,h]
  norm_num

theorem center_patch (v : Site) : v ∈ patch v := mem_patch.mpr (by simp)

theorem patch_card (v : Site) : (patch v).card ≤ 1000 := by
  simp [patch,move,box_card]

structure Tree (o : Site) where
  seen : Finset Site
  marks : Finset Site
  debit : ℝ
  origin : o ∈ marks
  connected : Animal.Rooted o seen
  tested : ∀ v ∈ seen, ∃ u ∈ marks, ‖v-u‖ ≤ 4
  attached : ∀ u ∈ marks, ∃ v ∈ insert o seen, ‖u-v‖ ≤ 4
  reach : ∀ u ∈ marks, ‖u-o‖ ≤ 8 * (seen.card : ℝ)

namespace Tree

variable {o v : Site} (T : Tree o)

def seed (o : Site) : Tree o where
  seen := ∅
  marks := {o}
  debit := 0
  origin := Finset.mem_singleton_self _
  connected := Animal.Rooted.empty _
  tested := by simp
  attached := by simp
  reach := by simp

def weight : ℝ := price T.marks.card T.seen.card T.debit

theorem weight_pos : 0 < T.weight := price_pos ..

def Near (v : Site) : Prop := ∃ u ∈ T.marks, ‖v-u‖ ≤ 4

theorem near_reach (h : T.Near v) :
    ‖v-o‖ ≤ 4 + 8 * (T.seen.card : ℝ) := by
  obtain ⟨u,hu,hd⟩ := h
  exact (norm_sub_le_norm_sub_add_norm_sub v u o).trans (add_le_add hd (T.reach u hu))

theorem count : T.seen.card ≤ 1000 * T.marks.card := by
  have hs : T.seen ⊆ T.marks.biUnion patch := by
    intro v hv
    obtain ⟨u,hu,hd⟩ := T.tested v hv
    exact Finset.mem_biUnion.mpr ⟨u,hu,mem_patch.mpr hd⟩
  refine (Finset.card_le_card hs).trans (Finset.card_biUnion_le.trans ?_)
  refine (Finset.sum_le_card_nsmul _ _ 1000 fun u _ => patch_card u).trans_eq ?_
  rw [smul_eq_mul,mul_comm]

def advance (h : T.Near v) (hv : v ∉ T.seen) (M : Finset Site)
    (hm : M ⊆ patch v) (a : ℝ) : Tree o where
  marks := T.marks ∪ M
  seen := insert v T.seen
  debit := T.debit + a
  origin := Finset.mem_union_left _ T.origin
  connected := by
    obtain ⟨u,hu,hd⟩ := h
    obtain ⟨w,hw,he⟩ := T.attached u hu
    exact T.connected.insert hw ((norm_sub_le_norm_sub_add_norm_sub v u w).trans
      (by linarith))
  tested := by
    intro w hw
    have hi : T.Near w := by
      rcases Finset.mem_insert.mp hw with rfl | he
      · exact h
      · exact T.tested w he
    obtain ⟨u,hu,hd⟩ := hi
    exact ⟨u,Finset.mem_union_left _ hu,hd⟩
  attached := by
    intro u hu
    rcases Finset.mem_union.mp hu with hu | hu
    · obtain ⟨w,hw,hd⟩ := T.attached u hu
      exact ⟨w,Finset.insert_subset_insert o (Finset.subset_insert v T.seen) hw,hd⟩
    · exact ⟨v,by simp,mem_patch.mp (hm hu)⟩
  reach := by
    intro u hu
    rw [Finset.card_insert_of_notMem hv,Nat.cast_add,Nat.cast_one]
    rcases Finset.mem_union.mp hu with hu | hu
    · linarith [T.reach u hu]
    · exact (norm_sub_le_norm_sub_add_norm_sub u v o).trans
        (by linarith [mem_patch.mp (hm hu),T.near_reach h])

theorem advance_weight (h : T.Near v) (hv : v ∉ T.seen)
    (M : Finset Site) (hm : M ⊆ patch v) (a : ℝ) :
    (T.advance h hv M hm a).weight =
      price (T.marks ∪ M).card (T.seen.card+1) (T.debit+a) := by
  simp only [weight,advance,Finset.card_insert_of_notMem hv]

end Tree

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Probe
end
