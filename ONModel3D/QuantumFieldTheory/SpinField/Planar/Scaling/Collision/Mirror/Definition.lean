module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Window
public import NonzeroQFT.RegularityNativeMirror
public import NonzeroQFT.RegularityMoment

/-! Plane reflection of two lists of magnetic insertions. Reflection
conjugates the first word, hence interchanges the two signs. The empty
word, repeated tests and overlaps within either word are allowed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Mirror

open Critical QFTInfra.Foundation
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (shiftProbe coordinateFieldMirror coordinateFieldMirror_reflect_apply)

abbrev Word := List RealTest × List RealTest

/-- Reflection about the time plane x₀ = t. -/
def point (t : ℝ) (x : Point 2) : Point 2 :=
  (coordinateFieldMirror 0).reflect (x - Pi.single 0 (2*t))

theorem point_apply (t : ℝ) (x : Point 2) (i : Fin 3) :
    point t x i = if i = 0 then 2*t - x i else x i := by
  rw [point, coordinateFieldMirror_reflect_apply]
  by_cases hi : i = 0 <;> simp [hi]

def reflect (t : ℝ) (f : RealTest) : RealTest :=
  shiftProbe (Pi.single 0 (2*t)) ((coordinateFieldMirror 0).reflectTest f)

theorem reflect_apply (t : ℝ) (f : RealTest) (x : Point 2) :
    reflect t f x = f (point t x) := rfl

def Above (t : ℝ) (f : RealTest) : Prop :=
  Window f ∧ ∀ x, f x ≠ 0 → t < x 0

def Supported (t : ℝ) (W : Word) : Prop :=
  (∀ f ∈ W.1, Above t f) ∧ ∀ f ∈ W.2, Above t f

def form (μ : FieldLaw 2) (t : ℝ) (W V : Word) : ℝ :=
  (moment μ (W.2.map (reflect t) ++ V.1) (W.1.map (reflect t) ++ V.2)).re

/-- A finite real linear combination of magnetic words. -/
abbrev Packet := List (ℝ × Word)

def Valid (t : ℝ) (L : Packet) : Prop := ∀ p ∈ L, Supported t p.2

def pairing (μ : FieldLaw 2) (t : ℝ) (L R : Packet) : ℝ :=
  (L.map fun p => (R.map fun q => p.1 * q.1 * form μ t p.2 q.2).sum).sum

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Mirror
end
