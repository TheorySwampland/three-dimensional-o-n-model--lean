module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Chamber.Solution.Segment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Chamber.Solution.Symmetry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Route.Lift

/-! Lift the signed linear problem to the original unprojected trajectory.
Each derivative is taken at zero on the same measured step. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

namespace Chamber

open Atlas (Cell Resolution)
open Reference.Intermediate (stop)
open scoped Classical

namespace Solution

open Pressure (Schedule Prefix)
open Pressure.Grid (canvas)
open Projection.Carrier (State)

set_option maxRecDepth 4096
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 180000

variable {χ : Resolution} {N m : ℕ} {c ρ τ : ℝ}
    {V U E W I : Type}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    {a ε k σ e K H α : ℝ} {ha : 0 ≤ a}
    {o : Projection.Section E (State W (sheet ε))}
    {A : V →L[ℝ] U} {R : E →L[ℝ] E} {R₀ : U →L[ℝ] U}
    {J : (Cell (χ.width N) → U) →L[ℝ] Pressure.Grid.Body (χ.width N) ha E}
    {T : ∀ i : Fin m, Pressure.Grid.Body (χ.width (N-i.val)) ha E →L[ℝ]
      Pressure.Grid.Body (χ.width (N-i.succ.val)) ha E}
    {f : Tower.Course I V W} {v : I} (d : Segment χ N m c ρ τ)
    (q : Solution ha d.path (χ.center N) o A J T f v k H K σ e α R R₀)

variable {a₀ : Schedule} {P : Prefix a₀} {Q : FieldLaw 2} {n : ℕ}
    {w : Pressure.Tower (fun i => Pressure.Grid.Body (χ.width (N-i)) ha E) N a₀.r P.C a₀.L}
    {Y : Type} [Fintype Y] {g : Reference.Observation.Grid n Y}
    (h : Pressure.Micro (P := P) (Cell (χ.width N) → U) w g Q)
    (hs : h.sign = Projection.bundle (fun _ => R₀))
    (ht : ∀ i, w.sign i = each (canvas (χ.width (N-i)) ha) R)
    (hd : ∀ i : Fin m, w.D i.val 0 = T i)

def route : Pressure.Route.Lift h q.system J ε α where
  input := Projection.bundle (fun _ => A)
  state := q.state
  pull := q.pull
  length := d.length
  cost := q.cost
  isometry := q.isometry
  initial x := by rw [hs]; exact q.input_sign x
  fixed i x := by rw [ht]; exact q.state_sign i x
  project i x hx := by rw [ht] at hx; exact q.project i x hx
  start := q.input
  transfer i x := by rw [hd i]; exact q.step i x

def action : q.system.Action :=
  q.mirror.action q.check (χ.pair N) (χ.center_pair N) q.weight

end Solution

end Chamber

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
