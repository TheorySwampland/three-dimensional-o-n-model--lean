module

public import UniqueCFT.Entropy.Loop.Corner.RightAngle

/-! Two horizontal advances with possibly different profiles above
and below the seam. The lower front is affine. Each upper front
uses finitely many affine functions in a measurable arrangement. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Incidence

open MeasureTheory Set Filter Real
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open TwoSided Inner.Polygon Shoulder.Corner

variable {S : Finset Sweep.Site → ℝ} {b T H m A : ℝ} {f : ℝ → ℝ}

def D (T m A : ℝ) := {z : ℂ | -T < z.im ∧ z.im < 0 ∧ -A - m*z.im < z.re}

def U (H : ℝ) (f : ℝ → ℝ) := {z : ℂ | 0 < z.im ∧ z.im < H ∧ f z.im < z.re}

def J (T H m A : ℝ) (f : ℝ → ℝ) := D T m A ∪ U H f

def pBase (S : Finset Sweep.Site → ℝ) (T m A y : ℝ) :=
  inside S (D T m A) (Complex.mk (-A - m*y) y)

def pNeg (S : Finset Sweep.Site → ℝ) (T H m A : ℝ) (f : ℝ → ℝ) (y : ℝ) :=
  inside S (J T H m A f) (Complex.mk (-A - m*y) y)

def pPos (S : Finset Sweep.Site → ℝ) (T H m A : ℝ) (f : ℝ → ℝ) (y : ℝ) :=
  inside S (J T H m A f) (Complex.mk (f y) y)

def F (S : Finset Sweep.Site → ℝ) (T H m A : ℝ) (f : ℝ → ℝ) :=
  ∫ y in Ioo (-T) 0, pBase S T m A y - pNeg S T H m A f y

def Profile (H : ℝ) (f : ℝ → ℝ) : Prop :=
  Measurable f ∧ ∃ P : Finset (ℝ × ℝ), ∀ y ∈ Ioo 0 H, ∃ p ∈ P, f y = p.1 + p.2*y

theorem measurable_D (T m A : ℝ) : MeasurableSet (D T m A) :=
  (measurableSet_lt measurable_const Complex.measurable_im).inter
    ((measurableSet_lt Complex.measurable_im measurable_const).inter
      (measurableSet_lt (measurable_const.sub (measurable_const.mul Complex.measurable_im))
        Complex.measurable_re))

theorem measurable_U (H : ℝ) (hf : Measurable f) : MeasurableSet (U H f) :=
  (measurableSet_lt measurable_const Complex.measurable_im).inter
    ((measurableSet_lt Complex.measurable_im measurable_const).inter
      (measurableSet_lt (hf.comp Complex.measurable_im) Complex.measurable_re))

theorem measurable_J (T H m A : ℝ) (hf : Measurable f) : MeasurableSet (J T H m A f) :=
  (measurable_D T m A).union (measurable_U H hf)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Incidence
end
