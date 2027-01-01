module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Cost.Scalar
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Space.Vacuum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Support.Real

/-! Keep the real vacuum and the whole graph on their original support. Only the graph and its empty vector use the common normalization. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Cost


open Finset Real
open Acceleration.Scalar
open Spherical.Projection (Canvas)
open Spherical.Projection.Carrier
open scoped Classical

variable {X G E : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℕ} {b p c D H : ℝ}

structure Gauge (u : Canvas X) (G E : Type) [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (k : ℕ) (b p c D H : ℝ) where
  base : 1 ≤ b
  power : 0 ≤ p
  tick : 1 ≤ k
  factor : 1 ≤ c
  positive : 0 ≤ D
  budget : 0 ≤ H
  empty : E
  small : ‖empty‖ ≤ c
  read : Finset X → G →L[ℝ] ℝ
  take : Finset X → G →L[ℝ] E
  scalar : ∀ i ∈ u.live, ‖read i‖ ≤ D * exp ((k:ℝ)*i.card)
  vector : ∀ i ∈ u.live, ‖take i‖ ≤ H

namespace Gauge

variable {u : Canvas X} (m : Gauge u G E k b p c D H)

def a (i : Finset X) := test (scale b p k i.card (m.read i))
def Y (i : Finset X) := Spherical.Projection.Carrier.read b p k c i.card (m.take i)
def vacuum := Spherical.Projection.Carrier.unit c m.empty

theorem norm : ‖m.vacuum‖ ≤ 1 := unit_norm m.factor m.small

theorem priced (i : Finset X) (hi : i ∈ u.live) :
    ‖m.a i‖ * exp (3*((k*i.card:ℕ):ℝ)) ≤ D :=
  scalar_bound m.base m.power _ (m.scalar _ hi)

theorem measured (i : Finset X) (hi : i ∈ u.live) :
    ‖m.Y i‖ * exp (2*((k*i.card:ℕ):ℝ)) ≤ H := by
  rw [Nat.cast_mul]
  exact read_cost m.base m.power (Nat.cast_nonneg _) m.factor _ (m.vector i hi)

end Gauge

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Cost
end
