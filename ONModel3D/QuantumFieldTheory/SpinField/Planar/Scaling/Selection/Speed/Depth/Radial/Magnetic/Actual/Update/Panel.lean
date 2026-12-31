module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Quadratic.Block
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Interior.Outer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Coefficient.Panel

/-! Common finite posterior and potential coefficients. The central
test is the sum over one child block. An order k posterior acting on
this test contributes to potential order k+1. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update

open Finset Reference Meet.Reading
open Meet.Taylor (table kernel)
open Recovery.Layer.Band.Tree (combine extract group le_combine)
open Recovery.Letter (Word)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Chain.Scale.Report.Gain.Carrier (energy)
open Chain.Scale.Report.Gain.Carrier.Balance (chunk partialWord crop move_inside child_room)
open scoped Classical

abbrev Layers (A : Type) := ∀ r, Word A r → ℝ

variable {A : Type} {m s k : ℕ}

def central (m s : ℕ) (H : Layers A) (x : Word A (combine s m)) :=
  ∑ d : ↥(box m), partialWord H s (crop (move_inside d.property (child_room m s)) x)

theorem central_group (m s : ℕ) (H : Layers A) (x : Word (Word A m) s) :
    central m s H ((group A s m).symm x) = chunk m (partialWord H s) x := rfl

variable [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {K : Channel (width m) A} {q : Letters A} (hc : Meet.Mixing.Interior K)
    (hq : ∀ U x, 0 < entries q U x)

def vary (s k : ℕ) (H : Fin k → Layers A) :=
  Meet.Coefficient.backward (table q hq (box (combine s m)))
    (kernel (Meet.Terminal.support hc s)) k (fun i => energy (H i) (combine s m))

def posterior (s k : ℕ) (H : Layers A) (f : Word A s → ℝ) :=
  vary hc hq s k (fun _ => H) (fun x => f (extract (le_combine s m) x))

def potential (s k : ℕ) (H : Layers A) :=
  ((k:ℝ)+1)⁻¹ • vary hc hq s k (fun _ => H) (central m s H)

theorem posterior_constant (s k : ℕ) (H : Layers A) :
    posterior hc hq s (k+1) H 1 = 0 :=
  Meet.Coefficient.cancel _ _ _ _

theorem posterior_zero (s : ℕ) (H : Layers A) (f : Word A s → ℝ) :
    posterior hc hq s 0 H f = Chain.Scale.Report.Gain.Variation.predict hq
      (Critical.Cut.box_subset (le_combine s m)) (Meet.Terminal.support hc s) f :=
  funext fun _ => Meet.Coefficient.identity _ _ _ _ _

theorem posterior_coeff (s k : ℕ) (H : Layers A) (f : Word A s → ℝ) (y : Word A s) :
    posterior hc hq s k H f y = PowerSeries.coeff k (Meet.Taylor.response
      ((table q hq (box (combine s m))).posterior (kernel (Meet.Terminal.support hc s)) y)
      (energy H (combine s m)) (fun x => f (extract (le_combine s m) x))) :=
  Meet.Coefficient.backward_apply _ _ _ _ _ _

theorem potential_coeff (s k : ℕ) (H : Layers A) (y : Word A s) :
    potential hc hq s k H y = ((k:ℝ)+1)⁻¹ * PowerSeries.coeff k (Meet.Taylor.response
      ((table q hq (box (combine s m))).posterior (kernel (Meet.Terminal.support hc s)) y)
      (energy H (combine s m)) (central m s H)) :=
  congrArg (((k:ℝ)+1)⁻¹ * ·) (Meet.Coefficient.backward_apply _ _ _ _ _ _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update
end
