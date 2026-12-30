module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Diagonal.Sensor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Motion.Moment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Insertion.Moment

/-! The finite spatial moment of the two actual lattice insertions.
The chord gate stays fixed during logarithmic differentiation. The
motion and sensor use absolute physical coordinates throughout. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Lattice

open Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point radius)
open Equator.Quiet.Profile.Insertion (Frame)
open Critical Motion
open scoped Topology

open Equator.Quiet.Profile.Insertion (cut)

structure Window where
  u : ℝ
  v : ℝ
  a : ℝ
  L : ℝ
  f : ℝ

def Window.shrink (b₂ b b₄ b_f C M : ℝ) : Window where
  u := exp (-b₂ * M)
  v := exp (-b * M)
  a := C * exp (-b₂ * M)
  L := exp (b₄ * M)
  f := exp (b_f * M)

def direction (t s h : ℝ) (x : Point 2) (u : ℝ) :=
  pushed t s x u (Diagonal.probe h (atPoint s x))

def drive (F : Frame) (w : Window) (t s h : ℝ) (x : Point 2) (u : ℝ) (z : Site) :=
  F.response w.u w.v z (cut w.f) (lengthLog t s x u) (direction t s h x u)

def coefficient (w : Window) (t s ε : ℝ) (x : Point 2) (u : ℝ) (y : Point 2) :=
  cut w.L y * (1 - cut w.a y) * movingGate s ε (lengthLog t s x u) y *
    (2 * (b t s x ⬝ᵥ y))

def entry (F : Frame) (w : Window) (t s ε h : ℝ) (x : Point 2) (u : ℝ) (z : Site) :=
  coefficient w t s ε x u (F.position z) * drive F w t s h x u z

def moment (F : Frame) (w : Window) (t s ε h : ℝ) (x : Point 2) (u : ℝ) :=
  ∑ z ∈ box (F.extent w.L), ((exp F.t)^3)⁻¹ * entry F w t s ε h x u z

def outer (t s n : ℝ) (x : Point 2) (u : ℝ) :=
  Cap.window n (atPoint s x) * (exp (6*t) * J s x u ^ 6 * probeFactor t s x u)

/-- The raw moment, before division by the square of the scalar amplitude. -/
def probe (F : Frame) (w : Window) (t s ε n h : ℝ) :=
  ∫ u in (0 : ℝ)..1, ∫ x, outer t s n x u * moment F w t s ε h x u

def sample (F : Frame) (w : Window) (a t s ε n h : ℝ) := probe F w t s ε n h / a^2

theorem sample_eq (F : Frame) (w : Window) (a t s ε n h : ℝ) :
    sample F w a t s ε n h =
      ∫ u, ∫ x, outer t s n x u * (moment F w t s ε h x u / a^2)
        ∂volume ∂volume.restrict (Ioc (0 : ℝ) 1) := by
  rw [sample, probe, intervalIntegral.integral_of_le zero_le_one]
  simp only [← mul_div_assoc, integral_div]


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Lattice
end
