module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest.AtLetterProduct

/-! Read the conditional numerator against any chosen letter. Velocity insertions act by multiplication after replacing this letter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest

open Filter Finset Meet Meet.Reading Meet.Reading.Orbit
open Meet.Reading.Orbit renaming weight → stageWeight
open scoped Topology Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {b : ℕ} {K : Channel b A} {hk : K.push q = q}

variable (e : Estimates hk) (i : Site) (x : ↥({i} : Finset Site) → A)

def numeratorLetter (e : Estimates hk) (i : Site) (x : ↥({i} : Finset Site) → A) :
    Module.End ℝ (regular hk) :=
  (eliminate e i).comp (flag {i} x)

theorem numerator_apply (f : regular hk) :
    numeratorLetter e i x f = eliminate e i (flag {i} x f) := rfl

theorem numerator_total (f : regular hk) :
    ∑ y : ↥({i} : Finset Site) → A, numeratorLetter e i y f = eliminate e i f := by
  simp only [numerator_apply,← map_sum]
  exact congrArg (eliminate e i) ((label (hk := hk)).total _ f)

theorem numerator_product (f g : regular hk) :
    numeratorLetter e i x (times f g) = times (numeratorLetter e i x f) (atLetter e i x g) := by
  rw [numerator_apply,numerator_apply,← atLetter_condition e i x (times f g),atLetter_times,← times_assoc,atLetter_condition]

theorem numerator_exterior {g : regular hk} (hg : eliminate e i g = g) (f : regular hk) :
    numeratorLetter e i x (times f g) = times (numeratorLetter e i x f) g := by
  rw [numerator_product,atLetter_fixed e i x hg]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest
end
