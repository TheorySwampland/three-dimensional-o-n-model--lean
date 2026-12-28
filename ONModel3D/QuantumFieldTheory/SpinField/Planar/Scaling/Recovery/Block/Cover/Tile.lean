module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Cover.Cube
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Block.Ball

/-! Select only tiles meeting the required set. Indexing by the odd-width lattice
controls the number of centers and the overlap of the enlarged cubes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Cover

open StatisticalMechanics PhaseDiagram.Pressure
open Stress.Fixed.Construction.Mesh.Root.Block (center width index index_mem mem_ball ball)

variable {o c i : Site} {r n M L : ℕ} {P A : Finset Site}

def grid (o : Site) (r : ℕ) (P : Finset Site) : Finset Site :=
  (P.image (index o r)).image (center o r)

theorem grid_cover (o : Site) (r : ℕ) (P : Finset Site) :
    P ⊆ (grid o r P).biUnion fun c => move c (box r) := by
  intro x hx
  exact Finset.mem_biUnion.mpr ⟨_,Finset.mem_image_of_mem (center o r)
    (Finset.mem_image_of_mem (index o r) hx),index_mem o r x⟩

theorem grid_inside (o : Site) (h : ∀ x ∈ P, move x (box (3*r)) ⊆ A) :
    ∀ c ∈ grid o r P, move c (box (2*r)) ⊆ A := by
  intro c hc
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hc
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hi
  exact fun y hy => h x hx (add (reverse (index_mem o r x)) hy (by omega))

theorem grid_card (h : P ⊆ move o (box ((M+2)*n))) (hl : n ≤ L*r) :
    (grid o r P).card ≤ count M L := by
  let m := (M+2)*L
  have hm : (M+2)*n ≤ m*width r + r := by
    have he := Nat.mul_le_mul_left (M+2) (hl.trans
      (Nat.mul_le_mul_left L (show r ≤ width r by unfold width; omega)))
    rw [← Nat.mul_assoc] at he
    exact he.trans (Nat.le_add_right _ r)
  have hs : P.image (index o r) ⊆ move 0 (box m) := by
    intro i hi
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hi
    apply mem_ball.mp
    rw [ball,center,smul_zero,add_zero]
    refine mem_cube.mpr fun j => ?_
    have := mem_cube.mp (h hx) j
    omega
  refine Finset.card_image_le.trans ((Finset.card_le_card hs).trans_eq ?_)
  rw [move,Finset.card_map,box_card]
  rfl

theorem grid_bounded (o : Site) (r : ℕ) (P : Finset Site) : bounded (grid o r P) r := by
  intro c
  let I := move (index o r c) (box 3)
  have hs : ((grid o r P).filter fun a =>
      ¬ Disjoint (move c (box r)) (move a (box (2*r)))) ⊆ I.image (center o r) := by
    intro a ha
    obtain ⟨hb,hc⟩ := Finset.mem_filter.mp ha
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨y,hy,hz⟩ := Finset.not_disjoint_iff.mp hc
    have ht : c ∈ ball o r i 3 := add hz (reverse hy) (by unfold width; omega)
    exact Finset.mem_image_of_mem _ (reverse (mem_ball.mp ht))
  refine (Finset.card_le_card hs).trans (Finset.card_image_le.trans ?_)
  rw [show I = move (index o r c) (box 3) from rfl,move,Finset.card_map,box_card]
  norm_num

theorem select (h : P ⊆ move o (box ((M+2)*n))) (hl : n ≤ L*r)
    (ha : ∀ x ∈ P, move x (box (3*r)) ⊆ A) :
    ∃ T : Finset Site, T.card ≤ count M L ∧
      (P ⊆ T.biUnion fun c => move c (box r)) ∧
      (∀ c ∈ T, move c (box (2*r)) ⊆ A) ∧ bounded T r :=
  ⟨grid o r P,grid_card h hl,grid_cover ..,grid_inside o ha,grid_bounded o r P⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Cover
end
