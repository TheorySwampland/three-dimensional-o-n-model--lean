module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Word.Traces
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer.Plane.Chart

/-! Ordered Euclidean observations in the physical plane Hilbert space.
Each clipping may choose its own rectangle containing the test support. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Lift

open Critical MeasureTheory
open Equator.Rigid.Special.Axis
open Equator.Loop.Time
open Selection.Letter.Packet.Field.Annulus (move)
open scoped InnerProductSpace

structure Cut where
  letter : Probe.Letter
  c : ℝ
  pos : 0 < c
  d : ℂ
  e : ℂ
  chart : Transfer.planeComplex '' tsupport letter.plane ⊆ Light.Plane.rectangle d e

abbrev Steps := List (ℝ × Cut)

variable {Q : FieldLaw 2} {M : MomentFamily 2} {hm : RepresentsMoments Q M}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def act (C : ℂ → H →L[ℂ] H) (B : Cut → H →L[ℂ] H) : Steps → H →L[ℂ] H
  | [] => 1
  | (s,b)::l => C ((s:ℂ)*Complex.I) * B b * act C B l

def observe (T : Probe.Traces hm) : Steps → ℝ → Field 2 → ℝ
  | [],_,_ => 1
  | (s,b)::l,t,w =>
    (T.observation b.letter b.pos).value (move (Pi.single 0 (t+s)) w) * observe T l (t+s) w

structure Wick (T : Probe.Traces hm) (C : ℂ → H →L[ℂ] H) (Ω : H)
    (B : Cut → H →L[ℂ] H) : Prop where
  clock : Probe.Clock C Ω
  self : ∀ b, IsSelfAdjoint (B b)
  norm : ∀ b, ‖B b‖ ≤ b.c
  expect : ∀ l : Steps, (∀ z ∈ l, 0 < z.1) →
    ⟪Ω,act C B l Ω⟫_ℂ = ((∫ w, observe T l 0 w ∂Q.toMeasure : ℝ) : ℂ)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Lift
end
