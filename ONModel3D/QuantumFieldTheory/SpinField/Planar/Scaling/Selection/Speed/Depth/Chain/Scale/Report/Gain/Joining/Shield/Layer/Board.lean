module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Raw.Factor

/-! The private atom of a cell is drawn from its child letters and
its local raw inputs. Crossing a cut is harmless when each input on
the far side has already been matched. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer

open Finset
open Frontier (Ordered)
open Raw (Draw Evidence)
open Raw.Exchange (splice patch Rows)
open scoped Classical ENNReal

variable {I : Type} {A : I → Type} {Λ S : Finset Site} {R : Finset I}
    {i j : I} {x y z : Draw Λ (∀ i, A i)}

structure Board (Λ : Finset Site) (A : I → Type) where
  letter : ∀ i, A i → A i → Prop
  equiv : ∀ i, Equivalence (letter i)
  child : I → I → Prop
  raw : I → ↥Λ → Prop

namespace Board

variable {B : Board Λ A}

def label (B : Board Λ A) (i : I) (x y : Draw Λ (∀ i, A i)) := B.letter i (x.2 i) (y.2 i)

structure Inputs (B : Board Λ A) (i : I) (x y : Draw Λ (∀ i, A i)) : Prop where
  letters : ∀ j, B.child i j → B.label j x y
  raw : ∀ j, B.raw i j → x.1 j = y.1 j

structure Cell (B : Board Λ A) (i : I) (x y : Draw Λ (∀ i, A i)) : Prop extends Inputs B i x y where
  atom : x.2 i = y.2 i

theorem label.refl (B : Board Λ A) (i : I) (x : Draw Λ (∀ i, A i)) : B.label i x x :=
  (B.equiv i).refl _

theorem label.symm (h : B.label i x y) : B.label i y x := (B.equiv i).symm h

theorem Cell.label_eq (h : B.Cell i x y) : B.label i x y := by
  unfold label
  rw [h.atom]
  exact (B.equiv i).refl _

structure Cross (B : Board Λ A) (S : Finset Site) (R : Finset I)
    (x y : Draw Λ (∀ i, A i)) : Prop where
  letters : ∀ i j, B.child i j → ¬ (i ∈ R ↔ j ∈ R) → B.label j x y
  raw : ∀ i j, B.raw i j → ¬ (i ∈ R ↔ j.val ∈ S) → x.1 j = y.1 j

theorem Cross.symm (h : B.Cross S R x y) : B.Cross S R y x :=
  ⟨fun i j he hu => (h.letters i j he hu).symm,fun i j he hu => (h.raw i j he hu).symm⟩

theorem Cross.old (h : B.Cross S R x y) (hi : i ∉ R) :
    B.Cell i x (splice S R x y) := by
  refine ⟨⟨?_,?_⟩,(ite_eq_right hi).symm⟩
  · intro j hj
    by_cases he : j ∈ R
    · have hh := h.letters i j hj (fun g => hi (g.mpr he))
      simpa only [label,splice,patch,ite_eq_left he] using hh
    simpa only [label,splice,patch,ite_eq_right he] using label.refl B j x
  intro j hj
  rw [Raw.Exchange.spin]
  split
  · exact h.raw i j hj (fun g => hi (g.mpr ‹_›))
  rfl

theorem Cross.new (h : B.Cross S R x y) (hi : i ∈ R) :
    B.Cell i y (splice S R x y) := by
  refine ⟨⟨?_,?_⟩,(ite_eq_left hi).symm⟩
  · intro j hj
    by_cases he : j ∈ R
    · simpa only [label,splice,patch,ite_eq_left he] using label.refl B j y
    have hh := h.symm.letters i j hj (fun g => he (g.mp hi))
    simpa only [label,splice,patch,ite_eq_right he] using hh
  intro j hj
  rw [Raw.Exchange.spin]
  split
  · rfl
  rename_i hn
  exact h.symm.raw i j hj (fun g => hn (g.mp hi))

variable [∀ i, Fintype (A i)] {K : Ordered I A (Pattern 2 Λ)}

def Feeds (B : Board Λ A) (K : Ordered I A (Pattern 2 Λ)) :=
  ∀ i x y, B.Inputs i x y → K.kernel i x.1 x.2 = K.kernel i y.1 y.2

theorem Cross.rows (h : B.Cross S R x y) (hk : B.Feeds K) : Rows K S R x y := by
  intro i
  split
  · exact (hk _ _ _ (h.new ‹_›).toInputs).symm
  exact (hk _ _ _ (h.old ‹_›).toInputs).symm

end Board

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer
end
