module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Delay.Price
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Specify a polynomial loss and one shell order before passing to an open neighborhood of the field law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Delay

open Critical NonGaussian Filter Real Set MeasureTheory Stress.Fixed
open Equator.Quiet.Profile.Insertion (Frame)
open QFTInfra.Foundation (Point radius)
open Source.Lattice (Window)
open Source.Motion (D)
open scoped Topology

variable {ν : Construction.Mesh.Grid.Law} {S : LatticeFamily} {p : RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S} {hp : p ≠ 0}

def CentralAt (s : Scene hν hS hp) (β : ℝ) :=
  Uniform s fun F w a m x C =>
    (∀ z : Point 2, ‖z‖ ∈ Icc (exp (-(9/10*m))) 1 →
      |raw F w 0 0 z| ≤ C*a*‖z‖^(-(4:ℝ))) ∧
    ∀ σ ∈ Icc (exp (-x)) 1, ∀ L ∈ Icc 1 (exp (m/4)), σ*L^2 ≤ 1/C →
    ∀ v ∈ Icc 0 (σ*L^2), ∀ z : Point 2, ‖z‖ ∈ Icc (exp (-(9/10*m))) L →
    |raw F w v σ z - raw F w 0 0 z| ≤ C*a*σ^(15/16:ℝ)*L^β*‖z‖^(-(4:ℝ))

def ShellAt (s : Scene hν hS hp) (n : ℕ) :=
  Uniform s fun F w a m x K =>
    ∀ σ ∈ Icc (exp (-x)) 1, ∀ L ∈ Icc 1 (exp (m/4)), σ*L^2 ≤ 1/K →
    ∀ y : Point 2, ‖y‖ ∈ Icc L (exp m) →
    ∀ v ∈ Icc 0 (log (D σ y)), |Seam.k F w v σ y| ≤
      K*a*L^(-(n:ℝ))*σ^(-(100:ℝ))*(1+‖y‖)^(-(4:ℝ))

def shellOrder (β : ℝ) := ⌈105/(1/(128*β))⌉₊

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Delay
end
