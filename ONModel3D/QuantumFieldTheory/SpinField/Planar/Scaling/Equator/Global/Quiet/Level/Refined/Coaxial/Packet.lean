module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Coaxial.Equation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Sector.Path

/-! Fixed parameter bounds and the moving stereographic frame for one angular piece. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Coaxial

open Metric Real Set Biarc
open Bow.Fan (Chart Sweep Wide radialSize)
open Latitude (widths belt)
open Stack.Portal (Tight pitch View Exact Rigid place above)
open scoped RealInnerProductSpace

def angle (s a : ℝ) := s - a/10^6

def lead (s a b : ℝ) := if s ≤ a/10^8 then 0 else b

def trail (t a b : ℝ) := if π-t ≤ a/10^8 then 0 else -b

def marker (g : Chart) (s a b r : ℝ) :=
  Stack.P g r (lead s a b) (angle s a)

structure Design (a b U u s t : ℝ) : Prop extends Sector.Cell U u s t a where
  chord : a ∈ Ioc (0:ℝ) (1/10^60)
  active : 0 < b
  lower : 0 < U
  range : u ∈ Icc U (π/2)
  small : 10^60*a ≤ u
  thin : 10^60*b ≤ a
  finer : 10^60*b*u ≤ a^2

structure Packet (E C β θ a b U u s t ε : ℝ) (g : Chart) (X Y : ℝ → Set ℂ)
    (Q : ℝ → Rigid) (T V M N : ℝ → ℝ) : Prop extends Design a b U u s t where
  tilt : θ ∈ belt
  move : Sweep C β X Y g
  wide : Wide θ g
  near_width : ∀ r ∈ widths, |radialSize θ g r-r| ≤ 1/1000
  large : 1 ≤ E
  error : ε ∈ Ioc (0:ℝ) (1/10^100)
  view : View E θ a ε g (lead s a b) (trail t a b) (marker g s a b) Q T V M N
  exact : Exact E θ a g (lead s a b) (trail t a b) Q T V M N

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Coaxial
