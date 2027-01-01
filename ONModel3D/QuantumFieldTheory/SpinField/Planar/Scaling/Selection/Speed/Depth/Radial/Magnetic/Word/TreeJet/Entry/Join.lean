module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Entry.Bundle
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Tower.Rows
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Concatenate disjoint observations at arbitrary depths and split their
output labels without altering the private law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet

open Finset WordJet PowerSeries
open scoped Classical

namespace Entry

open Critical Reference
open Meet.Erase (inputs rows)
open Meet.Reading (project)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical

variable {A I J ι : Type} [Fintype A] [Fintype I] [Fintype J] [Fintype ι] [DecidableEq ι]
    {m n b c j : ℕ} {K : Channel (width m) A} {S : Finset Site} {D E : Set Site}
    {P : Kernel (↥S → A) I} {Q : Kernel (↥S → A) J}

attribute [local instance] Bundle.finite

namespace Bundle

def mono (h : Bundle K n b D P) (hd : D ⊆ E) (hb : b ≤ c) : Bundle K n c E P where
  ι := h.ι
  item := h.item
  depth := h.depth
  card := h.card.trans hb
  within := h.within
  localize i := (h.localize i).trans hd
  separate := h.separate
  index := h.index
  product := h.product

def join (h : Bundle K n b D P) (g : Bundle K n c E Q) (hd : Disjoint D E) :
    Bundle K n (b+c) (D ∪ E) (P.join Q) := by
  let f : h.ι ⊕ g.ι → Ring := Sum.elim h.item g.item
  have ht (i : h.ι ⊕ g.ι) : support K (f i) ⊆ S := by
    cases i with
    | inl i => exact h.within i
    | inr i => exact g.within i
  have he (i : h.ι) (l : g.ι) : Disjoint (support K (h.item i)) (support K (g.item l)) :=
    disjoint_left.mpr fun _ hy hz => Set.disjoint_left.mp hd (h.localize i hy) (g.localize l hz)
  let e : I × J ≃ (∀ i, Output A (f i)) :=
    (Equiv.prodCongr h.index g.index).trans
      (Equiv.sumPiEquivProdPi (fun i => Output A (f i))).symm
  refine ⟨h.ι ⊕ g.ι,f,?_,?_,ht,?_,?_,e,?_⟩
  · rintro (i|i)
    · exact h.depth i
    exact g.depth i
  · rw [Fintype.sum_sum_type]
    exact Nat.add_le_add h.card g.card
  · rintro (i|i)
    · exact (h.localize i).trans Set.subset_union_left
    exact (g.localize i).trans Set.subset_union_right
  · rintro (i|i) (l|l) hn
    · exact h.separate (fun h' => hn (congrArg Sum.inl h'))
    · exact he i l
    · exact (he l i).symm
    exact g.separate (fun h' => hn (congrArg Sum.inr h'))
  intro x y
  change P.prob x y.1 * Q.prob x y.2 = _
  rw [Fintype.prod_sum_type,h.product,g.product]
  rfl

end Bundle

end Entry

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet
end
