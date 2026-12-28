module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Output.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Output.Active
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Signal.Limit.Contract

/-! Contract each allocation after taking its limit along the same stage.
The active law at a stage is indexed by its second coordinate. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Output

open Collision Filter
open FirstZero.Return (Tail)
open FirstZero.Orbit (stage)
open Collision.Signal (Matrix bareAt endpointAt contract tendsto_contract)
open Cloud (Stage)
open Collision.Projection (lead tail)
open Replica.Free (Legs)
open scoped Topology

variable {ν : Path}

theorem endpoint_limit_at (U : Tail) (hν : ∀ n, Active (ν n))
    (z : UnitFn) (Γ : Ring.Gauge) {R : ℝ} (hr : 0 < R) (k : ℕ) (s : ℝ)
    (P N : Stage → Legs) {G : Matrix}
    (ht : ∀ c i j l, Tendsto (fun a : Stage => bareAt (ν a.2) z Γ R a (P a) (N a) c i j l)
      (stage U : Filter Stage) (𝓝 (G c i j l))) :
    Tendsto (fun a => endpointAt (ν a.2) z Γ k s R a (P a) (N a)) (stage U : Filter Stage)
      (𝓝 (Projection.coefficient k * contract k (lead s) (tail s) G)) := by
  have hc := tendsto_contract (F := fun a : Stage => bareAt (ν a.2) z Γ R a (P a) (N a)) (G := G)
    k (lead s) (tail s) ht
  exact (hc.const_mul (Projection.coefficient k)).congr fun a =>
    (main_eq_at (hν a.2) z Γ hr k (lead s) (tail s) a (P a) (N a)).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Output
