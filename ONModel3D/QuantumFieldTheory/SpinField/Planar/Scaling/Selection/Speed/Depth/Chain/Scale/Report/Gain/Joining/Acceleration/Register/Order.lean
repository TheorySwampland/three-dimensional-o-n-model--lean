module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Register.Move
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fin.SuccPred


/-! Sort each packet by the lexicographic order of its anchors.
The sorted enumeration commutes with translations, so the order
of the graph product is unchanged. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Register

open Finset
open Precision.Count (Connected)
open Stress.Fixed.Construction.Mesh.Root
open Block (width width_pos)
open scoped Classical

variable {X Y Z : Finset Site} {x y z : Site} {H r u δ : ℝ} {m k n : ℕ}
    {D E : Finset (Finset Site)}

def key (X : Finset Site) := toLex (anchor X)

theorem key_shift (z : Site) (hX : X.Nonempty) :
    key (shift z X) = toLex z + key X := by
  rw [key,anchor_shift z hX]
  rfl

theorem Packet.key_injective (h : Packet H D) : Set.InjOn key (D : Set (Finset Site)) := by
  intro X hX Y hY he
  by_contra hn
  have hx := anchor_mem (h.connected _ hX).1
  have hy := anchor_mem (h.connected _ hY).1
  have ht : anchor X = anchor Y := toLex.injective he
  exact disjoint_left.mp (h.disjoint hX hY hn) hx (ht.symm ▸ hy)

def Packet.indexing (h : Packet H D) : ↥D ≃ ↥(D.image key) :=
  Equiv.ofBijective (fun X => ⟨key X.val,mem_image_of_mem key X.property⟩)
    ⟨fun X Y he => Subtype.ext (h.key_injective X.property Y.property
      (congrArg Subtype.val he)),by
      intro k
      obtain ⟨X,hX,hk⟩ := mem_image.mp k.property
      exact ⟨⟨X,hX⟩,Subtype.ext hk⟩⟩

def Packet.enumerate (h : Packet H D) : Fin D.card ≃ ↥D :=
  ((D.image key).orderIsoOfFin (card_image_of_injOn h.key_injective)).toEquiv.trans h.indexing.symm

theorem Packet.key_enumerate (h : Packet H D) (i : Fin D.card) :
    key (h.enumerate i).val = (D.image key).orderEmbOfFin
      (card_image_of_injOn h.key_injective) i := by
  let e := (D.image key).orderIsoOfFin (card_image_of_injOn h.key_injective)
  exact congrArg Subtype.val (h.indexing.apply_symm_apply (e i))

theorem Packet.increasing (h : Packet H D) :
    StrictMono (fun i => toLex (anchor (h.enumerate i).val)) := by
  change StrictMono (fun i => key (h.enumerate i).val)
  simp_rw [h.key_enumerate]
  exact (orderEmbOfFin _ _).strictMono

theorem Packet.unique_order (h : Packet H D) (hn : D.card = n)
    {f g : Fin n → ↥D}
    (hf : StrictMono fun i => key (f i).val) (hg : StrictMono fun i => key (g i).val) :
    f = g := by
  have he := (card_image_of_injOn h.key_injective).trans hn
  have h₁ := orderEmbOfFin_unique he (fun i => mem_image_of_mem key (f i).property) hf
  have h₂ := orderEmbOfFin_unique he (fun i => mem_image_of_mem key (g i).property) hg
  exact funext fun i => Subtype.ext (h.key_injective (f i).property (g i).property
    (congrFun (h₁.trans h₂.symm) i))

theorem Packet.enumerate_move (h : Packet H D) (m : ℕ) (z : Site) (i : Fin D.card) :
    ((h.move m z).enumerate (Fin.cast (move_card m z D).symm i)).val =
      shift (width m • z) (h.enumerate i).val := by
  let f := fun i : Fin D.card => (h.move m z).enumerate (Fin.cast (move_card m z D).symm i)
  let g : Fin D.card → ↥(Register.move m z D) := fun i =>
    ⟨shift (width m • z) (h.enumerate i).val,shift_mem.mpr (h.enumerate i).property⟩
  have hf : StrictMono (fun i => key (f i).val) := by
    intro i j hij
    exact (h.move m z).increasing ((Fin.cast_lt_cast _).mpr hij)
  have hg : StrictMono (fun i => key (g i).val) := by
    intro i j hij
    simp only [g,key_shift _ (h.connected _ (h.enumerate i).property).1,
      key_shift _ (h.connected _ (h.enumerate j).property).1]
    exact (add_lt_add_iff_left _).mpr (h.increasing hij)
  exact congrArg Subtype.val (congrFun
    ((h.move m z).unique_order (move_card m z D) (f := f) (g := g) hf hg) i)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Register
end
