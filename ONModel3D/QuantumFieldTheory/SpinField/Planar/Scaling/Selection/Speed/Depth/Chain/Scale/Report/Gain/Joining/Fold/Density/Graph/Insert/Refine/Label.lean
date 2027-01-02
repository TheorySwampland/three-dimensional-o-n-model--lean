module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Term.Raw
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Arm.Lattice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Expense
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Affine

/-! Pin only the old and new readings of the touching physical
legs. The protected grid bounds their number before choosing the
measurement depth or the arm length. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Insertion.Refine

open Finset Network Network.Flow
open Flow.Mark (placeLeg)
open Flow.Mark.Tree (nodes mem_nodes)
open QFTInfra.Foundation (Point)
open Term (touched)
open scoped Classical

variable {κ : Type} {F : Frame κ} (t : F.Tone) (j : ℕ) (z : Point 2) (a : ℤ)

def label (i : Item) :=
  Limb.lattice (Signal.step F j) (Limb.origin t) (placeLeg (z,F.tone a) i.pin)

def pins (m : ℕ) (p : Hulled) : Finset Signal.Mark :=
  let u := touched F p
  (univ.image fun i => label t j z a (u.2 i)) ∪
    (univ.image fun i => label t j z a ((u.2 i).refine (F.finer m)))

theorem pins_le (m : ℕ) (p : Hulled) : (pins t j z a m p).card ≤ 2*Term.count F p := by
  refine (card_union_le _ _).trans ((Nat.add_le_add card_image_le card_image_le).trans ?_)
  rw [card_univ,Fintype.card_fin,two_mul]
  exact le_rfl

variable {N : Tuning κ} {p : Hulled}

theorem capacity (hf : Fit F) (ha : Room.Ample F N F.bound)
    (he : Room.Entry F.protect F.ratio.val p.2 (F.finer N.finer) p.1) :
    (pins t j z a N.finer p).card ≤ 2*N.depth := by
  obtain ⟨S,hg,hs⟩ := ha.margins.grid
  exact (pins_le t j z a N.finer p).trans (Nat.mul_le_mul_left _
    ((he.count hg (Room.of_fit hf)).trans_eq hs.symm))

theorem covers {i : Item} (hi : i ∈ nodes p.1) (ht : (p.2,i) ∈ Touches F.protect) (m : ℕ) :
    label t j z a i ∈ pins t j z a m p ∧
    label t j z a (i.refine (F.finer m)) ∈ pins t j z a m p := by
  obtain ⟨l,rfl⟩ := mem_nodes.mp hi
  obtain ⟨k,hk⟩ := Room.back_surj (w := p.1) ht
  have he : (touched F p).2 k = p.1.2 l :=
    (Room.sift_back _ _ _ k).trans (congrArg p.1.2 hk)
  exact ⟨mem_union_left _ (mem_image.mpr ⟨k,mem_univ _,congrArg _ he⟩),
    mem_union_right _ (mem_image.mpr ⟨k,mem_univ _,by rw [he]⟩)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Insertion.Refine
end
