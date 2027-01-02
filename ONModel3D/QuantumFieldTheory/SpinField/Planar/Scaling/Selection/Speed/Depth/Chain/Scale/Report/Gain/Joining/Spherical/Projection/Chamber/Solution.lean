module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Chamber.Mirror
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Orientation.Action
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Layer.Resolve
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Plan.Course

/-! A verified lift of the physical pressure trajectory. The state
map is an isometry on the entire signed sheet, including multi-cell inputs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

namespace Chamber

open Atlas (Cell Space)
open Projection.Carrier (State)
open Tower
open scoped Classical

variable {V U E W I Z : Type} [TopologicalSpace I]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    {n b m : ℕ} {a c ρ τ ε k σ e K H α : ℝ}
    (ha : 0 ≤ a) (t : Tower.Path b m c ρ τ) (z : Z → Space)
    (o : Projection.Section E (State W (sheet ε)))
    (A : V →L[ℝ] U)
    (J : (Cell (t.n 0) → U) →L[ℝ] Pressure.Grid.Body (t.n 0) ha E)
    (T : ∀ i : Fin m, Pressure.Grid.Body (t.n i.castSucc) ha E →L[ℝ]
      Pressure.Grid.Body (t.n i.succ) ha E)
    (f : Course I V W) (v : I)

set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

def transport {i l : ℕ} (h : i = l*b)
    (D : Pressure.Grid.Body (l*b) ha E →L[ℝ] Pressure.Grid.Body l ha E) :
    Pressure.Grid.Body i ha E →L[ℝ] Pressure.Grid.Body l ha E := h.symm ▸ D

structure Solution (k H K σ e α : ℝ) (R : E →L[ℝ] E) (R₀ : U →L[ℝ] U) where
  companion : ∀ l, Cell l → W →L[ℝ] sheet ε
  bound : ∀ l i, ‖companion l i‖ ≤ H
  room : 1+H ≤ k
  layer : ∀ l, Pressure.Grid.Body (l*b) ha E →L[ℝ] Pressure.Grid.Body l ha E
  system : Projected (field ha companion bound room) t K V Z
  check : Verifies (field ha companion bound room)
    (slope ha companion bound room o α layer) t z system σ e
    (Carrier.coordinate f.q) (Carrier.insert f.s) (Carrier.insert (f.j v))
  weight : ∀ i l, system.P l i =
    (field ha companion bound room (t.n i)).c.change
      (field ha companion bound room (t.n i)).G (system.r l i)
  mirror : Projection.Orientation.Reflected (field ha companion bound room)
    (slope ha companion bound room o α layer) t
  direction : ∀ i, mirror.turn i = permutation ha W ε (t.n i)
  involution : ε^2 = 1
  sign : Signed o R ε
  preserves : ∀ x, ‖R x‖ = ‖x‖
  low : ∀ x, R₀ (A x) = ε • A x
  cost : ‖Projection.bundle (fun _ : Cell (t.n 0) => A)‖ ≤ 1
  isometry : ∀ i x, ‖inclusion ha companion bound room o (t.n i) x‖ = ‖x‖
  input : ∀ x, inclusion ha companion bound room o (t.n 0) (system.J x) =
    J (Projection.bundle (fun _ => A) x)
  step : ∀ (i : Fin m) x, inclusion ha companion bound room o (t.n i.succ) (system.A i x) =
    α • T i (inclusion ha companion bound room o (t.n i.castSucc) x)

end Chamber

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
