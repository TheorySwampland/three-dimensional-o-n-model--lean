module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Label

/-! A common finite list for all inner and outer template words. The two
lists use the same indices and each uses the empty word for padding. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow

open Critical (Spacing)
open Mobius (sphere)
open Mobius.Table (Inside Outside tab act ofLabel)

namespace Ends

variable {κ : Type} [Fintype κ]

open scoped Classical in
/-- All labels used in at least one column. -/
def book {α : Type} (x : κ → α →₀ ℝ) := Finset.univ.biUnion fun j => (x j).support

theorem support_book {α : Type} (x : κ → α →₀ ℝ) (j : κ) : (x j).support ⊆ book x := by
  classical
  exact fun _ hw => Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,hw⟩

theorem tab_book {a b : ℝ} (x : κ → Eliminate.Label a b →₀ ℝ) (j : κ) :
    ∑ i : book x, x j i.val • ofLabel i.val = tab (x j) := by
  rw [Finset.sum_coe_sort (book x) (fun i => x j i • ofLabel i),tab,Finsupp.sum]
  exact (Finset.sum_subset (support_book x j) fun i _ hi => by rw [Finsupp.notMem_support_iff.mp hi,zero_smul]).symm

variable {a b : ℝ} (c : κ → Eliminate.Label a b →₀ ℝ) (d : κ → Outside →₀ ℝ)

/-- A slot for each label in each book. -/
abbrev Slot := ↥(book c) ⊕ ↥(book d)

def inward : Slot c d → Pattern :=
  Sum.elim (fun i => Pattern.direct i.val) (fun _ => Pattern.blank)

def outward : Slot c d → Pattern :=
  Sum.elim (fun _ => Pattern.blank) (fun i => Pattern.inverted i.val)

theorem inward_injective (i : Slot c d) : Function.Injective (inward c d i).point := by
  cases i with
  | inl i => exact Pattern.direct_injective _
  | inr i => exact fun {j} => Fin.elim0 j

theorem outward_injective (i : Slot c d) : Function.Injective (outward c d i).point := by
  cases i with
  | inl i => exact fun {j} => Fin.elim0 j
  | inr i => exact Pattern.inverted_injective _

theorem inward_low_of_bound (hb : b ≤ Mobius.Table.unit/2) (i : Slot c d) (j : Fin (inward c d i).size) :
    QFTInfra.Foundation.radius ((inward c d i).point j) < 1/2 := by
  cases i with
  | inl i => exact Pattern.direct_low_of_bound hb _ j
  | inr i => exact Fin.elim0 j

theorem inward_low (c : κ → Inside →₀ ℝ) (d : κ → Outside →₀ ℝ)
    (i : Slot c d) (j : Fin (inward c d i).size) :
    QFTInfra.Foundation.radius ((inward c d i).point j) < 1/2 :=
  inward_low_of_bound c d le_rfl i j

theorem outward_high (i : Slot c d) (j : Fin (outward c d i).size) :
    2 < QFTInfra.Foundation.radius ((outward c d i).point j) ∧
      QFTInfra.Foundation.radius ((outward c d i).point j) < 4 := by
  cases i with
  | inl i => exact Fin.elim0 j
  | inr i => exact Pattern.inverted_high _ j

variable (Δ : ℝ) (τ : Spacing)

def takeInner (j : κ) : Slot c d → ℝ :=
  Sum.elim (fun i => c j i.val * (Pattern.direct i.val).stripUnit Δ τ) (fun _ => 0)

def takeOuter (j : κ) : Slot c d → ℝ :=
  Sum.elim (fun _ => 0) (fun i => d j i.val *
    (Pattern.reflectFactor i.val Δ * (Pattern.inverted i.val).stripUnit Δ τ))

/-- The finite template lists of the elimination. -/
def code : Ends κ where
  count := Fintype.card (Slot c d)
  inner i := inward c d ((Fintype.equivFin _).symm i)
  outer i := outward c d ((Fintype.equivFin _).symm i)
  right j i := takeInner c d Δ τ j ((Fintype.equivFin _).symm i)
  left j i := takeOuter c d Δ τ j ((Fintype.equivFin _).symm i)
  unit := τ

theorem code_right (j : κ) :
    (∑ i, (code c d Δ τ).right j i • ((code c d Δ τ).inner i).product Δ τ) = tab (c j) := by
  let f := fun i => takeInner c d Δ τ j i • (inward c d i).product Δ τ
  refine (Equiv.sum_comp (Fintype.equivFin (Slot c d)).symm f).trans ?_
  rw [Fintype.sum_sum_type]
  simp only [f,takeInner,inward,Sum.elim_inl,Sum.elim_inr,zero_smul,Finset.sum_const_zero,
    add_zero,mul_smul,Pattern.direct_product]
  exact tab_book _ _

theorem code_left (j : κ) :
    (∑ i, (code c d Δ τ).left j i • ((code c d Δ τ).outer i).product Δ τ) =
      act Δ (sphere 0 1 one_pos) (tab (d j)) := by
  let f := fun i => takeOuter c d Δ τ j i • (outward c d i).product Δ τ
  refine (Equiv.sum_comp (Fintype.equivFin (Slot c d)).symm f).trans ?_
  rw [Fintype.sum_sum_type,← tab_book d,map_sum]
  simp only [f,takeOuter,outward,Sum.elim_inl,Sum.elim_inr,zero_smul,Finset.sum_const_zero,
    zero_add]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_smul,Pattern.inverted_product,map_smul]

end Ends

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow
end
