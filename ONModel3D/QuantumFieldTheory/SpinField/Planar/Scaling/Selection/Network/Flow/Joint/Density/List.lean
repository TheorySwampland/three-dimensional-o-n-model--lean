module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Rotate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Linearity
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Orbit.Label
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Clearance

/-! The padded rows carry the same orthogonal color action as the unpadded exterior list. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density

open Critical
open Eliminate (Label low averaged turnList bandTurn turnList_averaged)
open Recovery.Letter.Restart.Symmetry (Signed)
open Letter.Packet.Field.Annulus.Symmetry (factor)
open Finsupp (linearCombination)
open Mark (Book)
open scoped RealInnerProductSpace Classical Matrix

namespace Color

variable {κ J : Type} [Fintype κ] [CommRing J] [Algebra ℝ J]
    {Q : FieldLaw 2} {Δ P : ℝ} (s : Spectrum Q Δ)
    (e : OrthonormalBasis κ ℝ (low Q Δ P))
    {F : Frame κ} {N : Tuning κ} {b : Book κ}

open Mark.Orbit (repaint turned_paint)
open Mobius.Table (Outside)
open Annulus (inputRow)

def price (b : Book κ) (x : Outside) :=
  Pattern.reflectFactor x b.base * (Pattern.inverted x).stripUnit b.base b.unit

def wordAt (b : Book κ) (x : Outside) :=
  (Pattern.inverted x).at b.unit Frame.unit

def quoteAt (b : Book κ) (Y : Rooted → J) (c : Fin 2) (x : Outside) : J :=
  price b x • Y (wordAt b x,Frame.unit,c)

theorem reading (he : F.ends = b.ends) (hm : Room.Margins F N)
    (Y : Rooted → J) (c : Fin 2) (k : κ) :
    inputRow F N c Y k = linearCombination ℝ (quoteAt b Y c) (b.right k) := by
  simp only [inputRow,Frame.sample,hm.core_eq]
  let f := fun i => Ends.takeOuter b.left b.right b.base b.unit k i •
    Y ((Ends.outward b.left b.right i).at b.unit Frame.unit,Frame.unit,c)
  rw [he]
  refine (Equiv.sum_comp (Fintype.equivFin (Ends.Slot b.left b.right)).symm f).trans ?_
  rw [Fintype.sum_sum_type,Finsupp.linearCombination_apply,Finsupp.sum]
  simp only [f,Ends.takeOuter,Ends.outward,Sum.elim_inl,Sum.elim_inr,zero_smul,
    Finset.sum_const_zero,zero_add]
  let h (w : Outside) := (b.right k w * price b w) • Y (wordAt b w,Frame.unit,c)
  change (∑ w : Ends.book b.right, h w.val) = _
  rw [Finset.sum_coe_sort _ h]
  have ha := Finset.sum_subset (Ends.support_book b.right k) (f := h) fun i _ hi => by
    simp [h,Finsupp.notMem_support_iff.mp hi]
  rw [← ha]
  exact Finset.sum_congr rfl fun i _ => mul_smul _ _ _

def Painted (b : Book κ) (Y : Rooted → J) : Prop :=
  ∀ (g : Signed (Fin 2)) (c : Fin 2) (x : Outside),
    factor g x.val.label • Y (wordAt b (Eliminate.turned (1,g) x),Frame.unit,g.perm c) =
      g.sign c • Y (wordAt b x,Frame.unit,c)

theorem covariant {d : κ → Outside →₀ ℝ} (he : F.ends = b.ends) (hm : Room.Margins F N)
    (hd : b.right = averaged s.system s.orthogonal e d)
    {Y : Rooted → J} (h : Painted b Y) :
    Covariant (turn s e) (fun c => inputRow F N c Y) := by
  have ht (c) : inputRow F N c Y = fun k =>
      linearCombination ℝ (quoteAt b Y c) (averaged s.system s.orthogonal e d k) := by
    rw [← hd]
    exact funext (reading he hm Y c)
  simp only [ht]
  apply orbit s e d (quoteAt b Y)
  intro g c x
  have hh : price b (Eliminate.turned (1,g) x) = price b x := by
    rw [turned_paint]
    rfl
  rw [quoteAt,hh,smul_comm,h g c x,quoteAt,smul_comm (price b x)]

end Color

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density
end
