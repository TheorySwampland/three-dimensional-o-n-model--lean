module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Chamber.Solution.Route
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Weight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Route.Weight

/-! The localization weights on both signed maps are the same weights
as in the spatial derivative estimate of the grid. -/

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

variable {χ : Resolution} {N m : ℕ} {c τ : ℝ}
    {V U E W I : Type}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    {a k σ e K H α : ℝ} {ha : 0 ≤ a}
    {o : Projection.Section E (State W (sheet (-1)))}
    {A : V →L[ℝ] U} {R : E →L[ℝ] E} {R₀ : U →L[ℝ] U}
    {J : (Cell (χ.width N) → U) →L[ℝ] Pressure.Grid.Body (χ.width N) ha E}
    {T : ∀ i : Fin m, Pressure.Grid.Body (χ.width (N-i.val)) ha E →L[ℝ]
      Pressure.Grid.Body (χ.width (N-i.succ.val)) ha E}
    {f : Tower.Course I V W} {v : I} (d : Segment χ N m c (χ.radius N) τ)
    (q : Solution ha d.path (χ.center N) o A J T f v k H K σ e α R R₀)

variable {a₀ : Schedule} {P : Prefix a₀} {Q : FieldLaw 2} {n : ℕ}
    {w : Pressure.Tower (fun i => Pressure.Grid.Body (χ.width (N-i)) ha E) N a₀.r P.C a₀.L}
    {Y : Type} [Fintype Y] {g : Reference.Observation.Grid n Y}
    (h : Pressure.Micro (P := P) (Cell (χ.width N) → U) w g Q)
    (hs : h.sign = Projection.bundle (fun _ => R₀))
    (ht : ∀ i, w.sign i = each (canvas (χ.width (N-i)) ha) R)
    (hd : ∀ i : Fin m, w.D i.val 0 = T i)

theorem weights : (q.route d h hs ht hd).Weights
    (fun l => Reference.Locality.weight (V := fun _ => U)
      (Projection.rate (χ.width N) τ (χ.radius N) (χ.center N l)))
    (fun l i => Pressure.Grid.Terms.weight (χ.width (N-i)) ha E τ (χ.radius N)
      (χ.center N l)) where
  input l x := by
    rw [System.W,q.check.weights]
    exact (Projection.bundle_weight _ (fun _ => A) x).symm
  state l i x := by
    refine (q.state_weight l i x).trans ?_
    rw [q.check.weights]
    rfl

end Solution

end Chamber

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
