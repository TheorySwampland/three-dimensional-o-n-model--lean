module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Chamber.Solution.Route

/-! Match the spatial action on the projected states to the involution
of the physical tower, including the microscopic input. -/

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
    {V U W I : Type}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    {a ε k σ e K H α : ℝ} {ha : 0 ≤ a}
    {κ : Type} {F : Network.Flow.Frame κ} {u : ℝ}
    {o : Projection.Section (Network.Flow.Slot.Mass F u) W} {hε : ε^2 = 1}
    {A : V →L[ℝ] U} {R : (Carrier.Common (Network.Flow.Slot.Mass F u)) →L[ℝ] (Carrier.Common (Network.Flow.Slot.Mass F u))} {R₀ : U →L[ℝ] U}
    {J : (Cell (χ.width N) → U) →L[ℝ] Pressure.Grid.Body (χ.width N) ha (Carrier.Common (Network.Flow.Slot.Mass F u))}
    {T : ∀ i : Fin m, Pressure.Grid.Body (χ.width (N-i.val)) ha (Carrier.Common (Network.Flow.Slot.Mass F u)) →L[ℝ]
      Pressure.Grid.Body (χ.width (N-i.succ.val)) ha (Carrier.Common (Network.Flow.Slot.Mass F u))}
    {f : Tower.Course I V W} {v : I} (d : Segment χ N m c ρ τ)
    (q : Solution ha d.path (χ.center N) (split o hε) A J T f v k H K σ e α R R₀)

variable {a₀ : Schedule} {P : Prefix a₀} {Q : FieldLaw 2} {n : ℕ}
    {w : Pressure.Tower (fun i => Pressure.Grid.Body (χ.width (N-i)) ha (Carrier.Common (Network.Flow.Slot.Mass F u))) N a₀.r P.C a₀.L}
    {Y : Type} [Fintype Y] {g : Reference.Observation.Grid n Y}
    (h : Pressure.Micro (P := P) (Cell (χ.width N) → U) w g Q)
    (hs : h.sign = Projection.bundle (fun _ => R₀))
    (ht : ∀ i, w.sign i = each (canvas (χ.width (N-i)) ha) R)
    (hd : ∀ i : Fin m, w.D i.val 0 = T i)

theorem respects (r : Pressure.Route.Reflection h)
    (hl : r.low = Orientation.low (χ.width N) U)
    (hf : ∀ i, r.field i =
      (Pressure.Grid.Orbit.spatial (χ.width (N-i)) ha (Network.Flow.Slot.Mass F u)).isometry) :
    Pressure.Route.Respects (q.route d h hs ht hd) (q.action d) r where
  input x := by rw [hl]; rfl
  field i x := by rw [hf]; exact q.state_mirror i x

end Solution

end Chamber

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
