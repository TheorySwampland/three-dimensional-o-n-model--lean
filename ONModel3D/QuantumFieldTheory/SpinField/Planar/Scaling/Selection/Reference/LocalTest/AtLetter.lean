module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest.LetterInverse

/-! Normalized replacement by a specified letter, via the actual exterior reciprocal. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest

open Filter Finset Meet Meet.Reading Meet.Reading.Orbit
open Meet.Reading.Orbit renaming weight → stageWeight
open scoped Topology Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {b : ℕ} {K : Channel b A} {hk : K.push q = q}

variable (e : Estimates hk) (i : Site) (x : ↥({i} : Finset Site) → A)

def atLetter (e : Estimates hk) (i : Site) (x : ↥({i} : Finset Site) → A) :
    Module.End ℝ (regular hk) :=
  (eliminate e i).comp ((flag {i} x).comp (multiply (reverse e (undoLetter e i x))))

theorem atLetter_apply (g : regular hk) :
    atLetter e i x g =
      eliminate e i (flag {i} x (times (reverse e (undoLetter e i x)) g)) := rfl

theorem atLetter_one : atLetter e i x ⟨_,regular_one e⟩ = ⟨_,regular_one e⟩ := by
  rw [atLetter_apply,times_unit e,conditional_undo e]

theorem atLetter_outer {f : regular hk} (hf : eliminate e i f = f) (g : regular hk) :
    atLetter e i x (times f g) = times f (atLetter e i x g) := by
  rw [atLetter_apply,atLetter_apply,← times_assoc,times_comm _ f,times_assoc,
    ← multiply_cut,← eliminate_outer e i hf,fixed_times e i f hf _ (eliminate_idem e i _)]

theorem atLetter_fixed {f : regular hk} (hf : eliminate e i f = f) :
    atLetter e i x f = f := by
  have he := atLetter_outer e i x hf ⟨_,regular_one e⟩
  rwa [times_unit e,atLetter_one,times_unit e] at he

theorem atLetter_mask (f g : regular hk) (he : flag {i} x f = flag {i} x g) :
    atLetter e i x f = atLetter e i x g := by
  rw [atLetter_apply,atLetter_apply,← multiply_cut,← multiply_cut,he]

theorem atLetter_outside (f : regular hk) : eliminate e i (atLetter e i x f) = atLetter e i x f :=
  eliminate_idem _ _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest
end
