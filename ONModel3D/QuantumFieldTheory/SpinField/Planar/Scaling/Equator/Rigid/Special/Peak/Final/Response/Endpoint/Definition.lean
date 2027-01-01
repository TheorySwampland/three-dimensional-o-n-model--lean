module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Trial.Model

/-! Replace either or both scalar insertions with their charged point terms.
The scalar coefficient of each replacement stays in the site multiplier. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Real Set Critical NonGaussian Stress.Fixed
open QFTInfra.Foundation (Point)
open Equator.Quiet.Profile.Insertion (Frame PositiveSource)
open Source.Expansion (Family affine Series Line Schedule)
open Source.Lattice (Window)
open Source.Insertion (cov coefficient)

namespace Endpoint


abbrev Mode := Bool × Bool

def Active (e : Mode) := e.1 = true ∨ e.2 = true

def sensor (F : Frame) (a u : ℝ) (z : Site) (ω : Point 2 → ℝ) (e : Bool) :
    Family :=
  if e then fun f => f (F.position z) • F.point (F.position z)
  else Source.Expansion.actual F a u z ω

def replace (F : Frame) (a u r : ℝ) (z : Site) (ω : Point 2 → ℝ) (e : Bool) :
    Family :=
  if e then fun f => f (F.position z) • Source.Expansion.spin F r z f
  else Source.Expansion.corrected F a (max u r) r z ω

def pair (F : Frame) (a u v : ℝ) (z : Site) (f ω : Point 2 → ℝ) (e : Mode) :=
  cov F f (sensor F a u 0 ω e.1 f) (sensor F a v z ω e.2 f)

def moved (F : Frame) (a u v r : ℝ) (z : Site) (f ω : Point 2 → ℝ) (e : Mode) :=
  cov F f (replace F a u r 0 ω e.1 f) (replace F a v r z ω e.2 f)

def read (F : Frame) (w : Window) (a : ℝ) (f ω : Point 2 → ℝ) (J : Site → ℝ)
    (i : Fin 3) (e : Mode) :=
  ∑ z ∈ box (F.extent w.L), J z * coefficient F w.a w.L i z * pair F a w.u w.v z f ω e

def factor (F : Frame) (e : Mode) (z : Site) :=
  if e.2 then depth (F.position z) ^ (1/16:ℝ) else 1

def Bound (F : Frame) (e : Mode) (J : Site → ℝ) := ∀ z, |J z| ≤ factor F e z

end Endpoint

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
end
