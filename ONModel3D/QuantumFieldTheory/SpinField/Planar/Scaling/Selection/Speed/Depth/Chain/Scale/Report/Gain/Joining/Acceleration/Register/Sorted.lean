module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Register.Shift
public import Mathlib.Data.Finset.Sort

/-! Enumerate the activated sites in lexicographic order.
Uniform integer translations preserve the order exactly. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Register

open Filter
open scoped Topology

open Finset
open scoped Classical
variable {X Y : Finset Site} {l : ℕ} {z : Site}

def lexIndex (X : Finset Site) : ↥X ≃ ↥(X.image toLex) :=
  Equiv.ofBijective (fun x => ⟨toLex x.val,mem_image_of_mem toLex x.property⟩)
    ⟨fun x y he => Subtype.ext (toLex.injective (show toLex x.val = toLex y.val from
      congrArg (fun t : ↥(X.image toLex) => t.val) he)),by
      intro y
      obtain ⟨x,hx,he⟩ := mem_image.mp y.property
      exact ⟨⟨x,hx⟩,Subtype.ext he⟩⟩

def sorted (X : Finset Site) (l : ℕ) (h : X.card = l) : Fin l ≃ ↥X :=
  ((X.image toLex).orderIsoOfFin ((card_image_of_injective _ toLex.injective).trans h)).toEquiv.trans
    (lexIndex X).symm

theorem lex_sorted (h : X.card = l) (i : Fin l) :
    toLex (sorted X l h i).val = (X.image toLex).orderEmbOfFin
      ((card_image_of_injective _ toLex.injective).trans h) i := by
  let e := (X.image toLex).orderIsoOfFin ((card_image_of_injective _ toLex.injective).trans h)
  exact congrArg Subtype.val ((lexIndex X).apply_symm_apply (e i))

theorem sorted_increasing (h : X.card = l) :
    StrictMono (fun i => toLex (sorted X l h i).val) := by
  simp_rw [lex_sorted]
  exact (orderEmbOfFin _ _).strictMono

theorem sorted_shift (h : X.card = l) (h' : Y.card = l) (e : shift z X = Y) (i : Fin l) :
    (sorted Y l h' i).val = z + (sorted X l h i).val := by
  subst Y
  have hm : StrictMono (fun j => toLex (z + (sorted X l h j).val)) := by
    intro a b hab
    exact (add_lt_add_iff_left (toLex z)).mpr (sorted_increasing h hab)
  have he := (card_image_of_injective _ toLex.injective).trans h'
  have hu := orderEmbOfFin_unique he (fun j => mem_image_of_mem toLex
    (add_mem.mpr (sorted X l h j).property)) hm
  exact toLex.injective ((lex_sorted h' i).trans (congrFun hu i).symm)


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Register
end
