module

public import Mathlib.Data.Set.Basic

@[expose] public section
noncomputable section

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Frame

open scoped Classical

variable {ι X : Type*}

/-- Take the coordinates in `I` from `p` and the complementary coordinates from `q`. -/
def splice (I : Set ι) (p q : ι → X) (i : ι) : X :=
  if i ∈ I then p i else q i

@[simp] theorem splice_of_mem {I : Set ι} (p q : ι → X) {i : ι} (hi : i ∈ I) :
    splice I p q i = p i := ite_eq_left hi

@[simp] theorem splice_of_notMem {I : Set ι} (p q : ι → X) {i : ι} (hi : i ∉ I) :
    splice I p q i = q i := ite_eq_right hi

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Frame
