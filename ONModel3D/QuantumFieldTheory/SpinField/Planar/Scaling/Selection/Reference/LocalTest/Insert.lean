module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest.Cut
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Action.Mask

/-! Read the one-letter insertion and channel pull identities on square-integrable tests. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest

open Filter Finset Meet Meet.Reading Submodule
open scoped Classical RealInnerProductSpace Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {q : Letters A} {S T : Finset Site} {i : Site}
open Letter.Reverse.Events
open Action (Mask Series)

def adjoin (i : Site) (S : Finset Site) (x : ↥({i} : Finset Site) → A) (y : ↥S → A) :
    ↥(insert i S) → A :=
  fun j => if h : j.val = i then x ⟨i,mem_singleton_self _⟩
    else y ⟨j.val,(mem_insert.mp j.property).resolve_left h⟩

omit [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem adjoin_head (i : Site) (S : Finset Site) (x : ↥({i} : Finset Site) → A) (y : ↥S → A) :
    head i S (adjoin i S x y) = x := by
  funext j
  obtain ⟨j,hj⟩ := j
  obtain rfl := mem_singleton.mp hj
  exact dite_eq_left rfl

omit [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem adjoin_tail (h : i ∉ S) (x : ↥({i} : Finset Site) → A) (y : ↥S → A) :
    tail i S (adjoin i S x y) = y := by
  funext j
  have hn : j.val ≠ i := fun he => h (he ▸ j.property)
  exact dite_eq_right hn

def indicator (q : Letters A) : Mask A (Hilbert q) where
  mark S x := (restrict q S x).toLinearMap
  total := partition
  nested h := nested h

theorem insert_cut (h : i ∉ S) (x : ↥({i} : Finset Site) → A) (y : ↥S → A)
    (f : Hilbert q) :
    cut (insert i S) (adjoin i S x y) f = cut S y (cut {i} x f) := by
  have he := ((indicator q).events Unit).insert_mark i S (adjoin i S x y) (Series.embed f)
  rw [adjoin_head,adjoin_tail h,(indicator q).embed,(indicator q).embed,(indicator q).embed] at he
  have hm := congrArg (Series.term 0) he
  rw [Series.term_embed,Series.term_embed,ite_eq_left rfl,ite_eq_left rfl] at hm
  exact hm

theorem insert_pull {b : ℕ} (K : Channel b A) (h : i ∉ S)
    (x : ↥({i} : Finset Site) → A) (y : ↥S → A) (f : Hilbert q) :
    (indicator q).pull K (insert i S) (adjoin i S x y) f =
      (indicator q).pull K S y ((indicator q).pull K {i} x f) := by
  have he := ((indicator q).events Unit).insert_pull K h (adjoin i S x y) (Series.embed f)
  rw [adjoin_head,adjoin_tail h,(indicator q).pull_embed,(indicator q).pull_embed,
    (indicator q).pull_embed] at he
  have hm := congrArg (Series.term 0) he
  rw [Series.term_embed,Series.term_embed,ite_eq_left rfl,ite_eq_left rfl] at hm
  exact hm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest
end
