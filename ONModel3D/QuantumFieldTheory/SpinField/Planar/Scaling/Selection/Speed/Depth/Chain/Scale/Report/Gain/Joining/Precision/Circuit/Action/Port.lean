module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Action.Read
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Action.Stack

/-! Keep the previous retained term, the activated inputs and the untouched letters as three disjoint kinds of physical slots. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Action

open Finset Network Network.Flow
open Letter.Period.Magnetic (N)
open Letter.Period.Magnetic.Initial (Tested)
open Function (update update_self update_of_ne update_eq_self)
open Calibration Acceleration
open scoped Classical

variable {I : Type} [DecidableEq I] {P : I → Type} [∀ i, MeasurableSpace (P i)]
    {U V W : Type} [MeasurableSpace U] [MeasurableSpace V] [MeasurableSpace W]
    {S D : Finset I} {i : I}
    {a : (∀ j, N (P j)) → N U} {b : (∀ j, N (P j)) → N V}

set_option maxHeartbeats 900000

open Acceleration.Support (Fiber Space)
open Letter.Period.Magnetic.Initial.Place (blank)

inductive Port
  | old
  | group (X : Finset Site)
  | letter (x : Site)
deriving DecidableEq

variable {κ : Type} {F : Frame κ} {u v r : ℝ} {B : Finset Site}

def Atom (F : Frame κ) (u v r : ℝ) (B : Finset Site) : Port → Type
  | .old => Fiber F v r B
  | .group X => Fiber F v r X
  | .letter _ => Slot.Local F u

instance measurableAtom (i : Port) : MeasurableSpace (Atom F u v r B i) :=
  match i with
  | .old => inferInstanceAs (MeasurableSpace (Fiber F v r B))
  | .group X => inferInstanceAs (MeasurableSpace (Fiber F v r X))
  | .letter _ => inferInstanceAs (MeasurableSpace (Slot.Local F u))

abbrev Input (F : Frame κ) (u v r : ℝ) (B : Finset Site) :=
  ∀ i, N (Atom F u v r B i)

def base (F : Frame κ) (u v r : ℝ) (B : Finset Site) : ∀ i, Atom F u v r B i
  | .old => Acceleration.Support.unit F v r B
  | .group X => Acceleration.Support.unit F v r X
  | .letter _ => blank F u

def point (η : Wide) : ∀ i, Atom F u v r B i → N (Atom F u v r B i)
  | .old => Acceleration.Support.point η
  | .group _ => Acceleration.Support.point η
  | .letter _ => Slot.point η

def packed (o : Space F v r B) (a : ∀ X, Space F v r X)
    (z : Site → Slot.Mass F u) : Input F u v r B
  | .old => o
  | .group X => a X
  | .letter x => z x

theorem identifies (η : Wide) (i : Port)
    (f g : N (Atom F u v r B i) → ℝ) (hf : Tested f) (hg : Tested g)
    (he : ∀ z, f (point η i z) = g (point η i z)) : f = g := by
  cases i with
  | old => exact Parent.on_points η hf hg he
  | group _ => exact Parent.on_points η hf hg he
  | letter _ => exact hf.ext_point η hg he

variable {S : Finset Port} {a : Input F u v r B → N U} {b : Input F u v r B → N V}

theorem compare (η : Wide) (ha : Uses S a) (hb : Uses S b)
    {T : N U →L[ℝ] ℝ} {T' : N V →L[ℝ] ℝ} (hT : Tested T) (hT' : Tested T')
    (he : ∀ x : ∀ i, Atom F u v r B i,
      T (a (fun i => point η i (x i))) = T' (b (fun i => point η i (x i))))
    (x : Input F u v r B) : T (a x) = T' (b x) :=
  read (base F u v r B) (point η) (identifies η) ha hb hT hT' he x

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Action
end
