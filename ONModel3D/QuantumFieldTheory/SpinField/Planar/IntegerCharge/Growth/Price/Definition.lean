module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Sample.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Result.Basic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Spread
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Zero
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Box

/-! Price the two-point function at scale r by the largest value
of t² G(t) for 0 ≤ t ≤ r, divided by r². The price is monotone and
its loss under a finite contraction is at most quadratic. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Price

open Filter Critical Critical.Interaction NonGaussian Scaling QFTInfra.Foundation
open Harmonic.Spatial (unit)
open Scaling.Collision.Ring (reach spinUnit)
open Scaling.FirstZero.Return (Tail)
open scoped Topology

structure Shape (g : ℝ → ℝ) : Prop where
  pos : ∀ {r : ℝ}, 0 < r → 0 < g r
  anti : ∀ {r t : ℝ}, 0 < r → r ≤ t → g t ≤ g r
  continuous : ∀ {r : ℝ}, 0 < r → ContinuousAt g r
  small : Tendsto (fun t => t ^ 2 * g t) (𝓝[>] 0) (𝓝 0)

def envelope (g : ℝ → ℝ) (r : ℝ) :=
  sSup ((fun t => t ^ 2 * g t) '' Set.Icc 0 r) / r ^ 2

def kernel (g : ℝ → ℝ) (x y : Point 2) := g (radius (x-y))

def volume {ν : History.State} (A : Sample.Family ν) (r : ℝ) (n : ℕ) :=
  unit n ^ 3 * spinUnit A.z n ^ 2 * boxSum ν (reach n r)

def mass {ν : History.State} (A : Sample.Family ν) (U : Tail) (r : ℝ) :=
  limUnder (U.val : Filter ℕ) (volume A r)

abbrev profile {ν : History.State} (A : Sample.Family ν) (U : Tail) :=
  Sample.radial (A.F U)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Price
end
