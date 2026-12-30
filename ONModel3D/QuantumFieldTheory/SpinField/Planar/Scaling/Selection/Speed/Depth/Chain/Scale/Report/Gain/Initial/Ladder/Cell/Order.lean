module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Ladder.Degrade.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Ladder.Split.Cell

/-! Reorder the projection cells of the children by the parent
row they belong to. This uses only half-open subdivisions, so the
partition identity is exact at every lattice width. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder.Cell

open StatisticalMechanics Finset
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Layer.Band.Tree (combine child)
open Recovery.Letter.Piece (Index Row room cell Inside next position)
open Degrade (Branch Order)
open scoped Classical

variable {q r n L : ℕ} {c i : Site}

def order (q r : ℕ) : Order q r :=
  (((pairIndex q r).prodCongr (digit 1)).trans (pairIndex (q*r) (width 1))).trans
    ((Split.renameIndex (Nat.mul_comm _ _)).trans
      (((digit 1).prodCongr (pairIndex q r)).trans (pairIndex (width 1) (q*r))).symm)

theorem rename {a b : ℕ} (h : a = b) (x : Index a) :
    room c L i (Split.renameIndex h x) = room c L i x := by
  subst b
  rfl

theorem room_cell (a : Row q r) : room c L i (pairIndex q r a) = cell c L i a :=
  (cell_pair a.1 a.2).symm

theorem order_cell (a : Row q r) (d : Branch) :
    cell c L (child 1 i (order q r (a,d)).1) (order q r (a,d)).2 =
      room c (combine 1 L) i (pairIndex (q*r) (width 1) (pairIndex q r a,digit 1 d)) := by
  let u := ((digit 1).prodCongr (pairIndex q r)).trans (pairIndex (width 1) (q*r))
  have h : u (order q r (a,d)) = Split.renameIndex (Nat.mul_comm _ _)
      (pairIndex (q*r) (width 1) (pairIndex q r a,digit 1 d)) := u.apply_symm_apply _
  rw [← room_cell,← room_child]
  change room c (combine 1 L) i (u (order q r (a,d))) = _
  rw [h,rename]

private theorem cover (a : Index n) :
    univ.biUnion (fun d => room c L i (pairIndex n (width 1) (a,digit 1 d))) = room c L i a := by
  ext x
  rw [mem_biUnion]
  refine ⟨fun ⟨d,_,hd⟩ => room_pair_subset _ _ hd,fun hx => ?_⟩
  obtain ⟨b,hb⟩ := (mem_filter.mp hx).2.exists_next
    (Stress.Fixed.Construction.Mesh.Root.Block.width_pos 1)
  refine ⟨(digit 1).symm b,mem_univ _,?_⟩
  rw [Equiv.apply_symm_apply,← cell_pair]
  exact mem_filter.mpr ⟨hx,hb⟩

theorem sum_cell (a : Row q r) (f : Site → ℝ) :
    ∑ x ∈ cell c (combine 1 L) i a, f x =
      ∑ d, ∑ x ∈ cell c L (child 1 i (order q r (a,d)).1) (order q r (a,d)).2, f x := by
  simp_rw [order_cell]
  rw [← room_cell,← cover,sum_biUnion]
  intro d _ d' _ h
  exact room_apart fun he => h ((digit 1).injective
    (congrArg Prod.snd ((pairIndex _ _).injective he)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder.Cell
end
