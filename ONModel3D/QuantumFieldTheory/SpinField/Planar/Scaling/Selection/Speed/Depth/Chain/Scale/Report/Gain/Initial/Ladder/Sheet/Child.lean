module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Ladder.Sheet.Depth
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Ladder.Sheet.Base
import Mathlib.Tactic.Ring

/-! The rows of a child retain a definite side in the parent.
Independent draws of its public heights flatten to independent draws
over the whole parent. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder.Sheet

open MeasureTheory StatisticalMechanics
open Stress.Fixed.Construction.Mesh.Root
open Recovery.Layer.Band.Tree (combine width_combine child child_mem child_subset)
open Recovery.Letter.Piece (Index)
open Block (width tile)
open scoped Classical

variable {c i : Site} {g L q M : ℕ}

theorem room_prefix (h : q ∣ M) (a : Index M) :
    ∃ b : Index q, ∀ (c : Site) (L : ℕ) (i : Site),
      Recovery.Letter.Piece.room c L i a ⊆ Recovery.Letter.Piece.room c L i b := by
  obtain ⟨t,rfl⟩ := h
  obtain ⟨⟨b,e⟩,rfl⟩ := (pairIndex q t).surjective a
  exact ⟨b,fun _ _ _ => room_pair_subset b e⟩

def childLabel (d : ↥(box g)) (a : Index q) : Index q :=
  (room_prefix (dvd_mul_left q (width g)) (pairIndex (width g) q (digit g d,a))).choose

theorem child_room (d : ↥(box g)) (a : Index q) :
    Recovery.Letter.Piece.room c L (child g i d) a ⊆
      Recovery.Letter.Piece.room c (combine g L) i (childLabel d a) := by
  rw [← room_child d a]
  exact (room_prefix (dvd_mul_left q (width g)) _).choose_spec _ _ _

theorem child_full {x : Site} (hx : x ∈ tile c (combine g L) i) :
    ∃ b : ↥(box g), x ∈ tile c L (child g i b) := by
  rw [Recovery.Layer.Band.Tree.tile_combine,Block.mem_ball,
    ← add_sub_cancel (width g • i) (Block.index c L x),mem_move] at hx
  exact ⟨⟨_,hx⟩,Block.mem_tile.mpr (add_sub_cancel _ _).symm⟩

theorem child_apart {I : Type} {D : Site → I → Finset Site}
    (h : ∀ i, Pairwise fun j k => Disjoint (D i j) (D i k))
    (ht : ∀ i j, D i j ⊆ tile c L i) :
    Pairwise fun x y : ↥(box g) × I =>
      Disjoint (D (child g i x.1) x.2) (D (child g i y.1) y.2) := by
  rintro ⟨a,x⟩ ⟨b,y⟩ hne
  refine Finset.disjoint_left.mpr fun z hz hw => ?_
  have he : child g i a = child g i b := Block.tile_unique (ht _ _ hz) (ht _ _ hw)
  have ha : a = b := Subtype.ext (add_left_cancel he)
  subst b
  exact Finset.disjoint_left.mp (h _ fun hxy => hne (congrArg (a,·) hxy)) hz hw

theorem child_width (g L : ℕ) : (width L : ℝ) ≤ width (combine g L) := by
  rw [width_combine]
  exact Nat.cast_le.mpr (Nat.le_mul_of_pos_right _ (Block.width_pos g))

theorem child_height {E H D : Type} [Fintype H] [Fintype D] [MeasurableSpace E]
    {π : Measure E} [IsProbabilityMeasure π] {f : E → H → unitInterval}
    (hf : MeasurePreserving f π volume) :
    MeasurePreserving (fun e : D → E => fun z : D × H => f (e z.1) z.2)
      (Measure.pi fun _ : D => π) volume := by
  have hc : MeasurePreserving (MeasurableEquiv.curry D H unitInterval).symm
      (Measure.pi fun _ : D => (volume : Measure (H → unitInterval))) volume := by
    refine ⟨(MeasurableEquiv.curry D H unitInterval).symm.measurable,?_⟩
    refine (Measure.pi_eq (μ := fun _ : D × H => (volume : Measure unitInterval)) fun s hs => ?_).symm
    rw [MeasurableEquiv.map_apply]
    have he : (MeasurableEquiv.curry D H unitInterval).symm ⁻¹' Set.univ.pi s =
        Set.univ.pi fun b => Set.univ.pi fun k => s (b,k) := by
      ext x
      simp only [Set.mem_preimage,Set.mem_univ_pi,Prod.forall]
      rfl
    rw [he,Measure.pi_pi]
    simp_rw [volume_pi_pi]
    rw [Fintype.prod_prod_type]
  exact hc.comp (measurePreserving_pi (fun _ : D => π) (fun _ => volume) fun _ => hf)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder.Sheet
end
