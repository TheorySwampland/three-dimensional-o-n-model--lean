module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Vertical.Mirror.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Lower.Gauge

/-! The cost of a marked site is the actual covariance on the chosen
tail. Its reflected shell has the identical cost at the other end. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Vertical

open QFTInfra.Foundation
open Cloud (Stage atom)
open NonGaussian.Harmonic.Spatial (point)
open Replica.Free (Dose)

def priceAt (Γ : Ring.Gauge) (a : Stage) (l : Site) := Γ.kernel 0 (point a.2 l)

def weightedAt (Γ : Ring.Gauge) (p : Pick) : Dose := (priceAt Γ p.1.2 p.2)⁻¹ • atom p.2

def shellAt (b : Bool) (Γ : Ring.Gauge) (r : ℝ) := Γ.shell (center b) (inward b) r

def markedAt (b : Bool) (Γ : Ring.Gauge) (r : ℝ) (a : Stage) (i j : ℕ) :=
  Cloud.raise (Lower.window (shellAt b Γ r) a.2) (Cloud.power (Cloud.spot (center b) a) i j)

theorem shell_power (b : Bool) (Δ : ℝ) : shellAt b (Ring.homogeneous Δ) = ringAt b Δ := rfl

theorem marked_power (b : Bool) (Δ : ℝ) : markedAt b (Ring.homogeneous Δ) = marked b Δ :=
  rfl

theorem weighted_power (Δ : ℝ) : weightedAt (Ring.homogeneous Δ) = weighted Δ := rfl

theorem price_power (Δ : ℝ) : priceAt (Ring.homogeneous Δ) = price Δ := rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Vertical
end
