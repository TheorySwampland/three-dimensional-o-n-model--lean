module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Endpoint.Line
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Trim.Integral
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Response.Endpoint.Approx
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Change only the second physical aperture on a fixed positive path. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Real Set Critical NonGaussian Stress.Fixed
open QFTInfra.Foundation (Point)
open Equator.Quiet.Profile.Insertion (Frame CompactSource)
open Source.Expansion (affine vary)
open Source.Lattice (Window)
open Source.Insertion (cov drift driveTest coefficient)

variable {F : Frame} {w : Window} {f g k ω b W : Point 2 → ℝ} {x : Point 2}
    {J : Site → ℝ} {i : Fin 3} {a t u v : ℝ}

open Source.Expansion (Series)
open Interpolate (Controlled Increment)
variable {C D p K L ε : ℝ}

open Equator.Quiet.Profile.Insertion (PositiveSource)
open Source.Expansion (Schedule Line)

namespace Offset

variable {B H M b l q r X p' : ℝ} {S : Schedule F.ν B} {z : Site}

open Equator.Quiet.Profile (Primitive)
open Equator.Quiet.Profile.Insertion.Frame (Shell)
open Equator.Quiet.Profile.Insertion.Frame.Shell (δ)

variable {G : Primitive.Control} {Y : Shell F.ν B G} {R : ℝ}


open Moment.Trial (Length SourceData Budget schedule)
open Source.Tail (Patch)
open Variation (Power)
open Moment.Endpoint (Mode)

def widen (w : Window) (v : ℝ) : Window := {w with v := v}

def gap (F : Frame) (w : Window) (a : ℝ) (f ω g : Point 2 → ℝ)
    (J : Site → ℝ) (i : Fin 3) (v : ℝ) (e : Mode) (t : ℝ) :=
  (Endpoint.read F (widen w v) a (affine f g (t/2)) ω J i e -
    Endpoint.read F w a (affine f g (t/2)) ω J i e) * partition F f g t

structure Setup (F : Frame) (Y : Shell F.ν B G) (w : Window)
    (M a q p C l H R : ℝ) (f ω g : Point 2 → ℝ) : Prop where
  packet : Packet F Y w M a q p C l
  data : SourceData f g B H
  sign : 0 ≤ B
  holder : 0 ≤ H
  height : Length F w ω M p R
  threshold : Budget Y C H R
  mass : Y.P.C^2 ≤ R
  lower : R⁻¹ ≤ w.a
  higher : 4*w.L ≤ R
  patch : Patch F Y.P f g (F.mass f)

def Rates (F : Frame) (w : Window) (a : ℝ) (f ω g : Point 2 → ℝ)
    (J : Site → ℝ) (i : Fin 3) (v : ℝ) (e : Mode) (R l σ : ℝ) : Prop :=
  Series (R^100*l^(-(14:ℝ))) (gap F w a f ω g J i v e) ∧
    ∀ t ∈ Icc (0:ℝ) (1/2), |gap F w a f ω g J i v e t| ≤ R^100*v^(σ/2)

end Offset

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
