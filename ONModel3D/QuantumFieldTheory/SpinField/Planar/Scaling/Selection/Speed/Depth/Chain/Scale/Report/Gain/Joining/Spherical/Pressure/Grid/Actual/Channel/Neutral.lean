module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Actual.Channel.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Chamber.Solution.Reflection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Chamber.Paths

/-! Use the whole signed pressure trajectory for the neutral boundary problem. -/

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

variable {χ : Resolution} {N : ℕ} {c ρ τ : ℝ}
    {V U W I : Type}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    {a k σ e K H : ℝ} {ha : 0 ≤ a}
    {κ : Type} {F : Network.Flow.Frame κ} {u : ℝ}
    {o : Projection.Section (Network.Flow.Slot.Mass F u) W} {hε : (1:ℝ)^2 = 1}
    {A : V →L[ℝ] U} {R : (Carrier.Common (Network.Flow.Slot.Mass F u)) →L[ℝ] (Carrier.Common (Network.Flow.Slot.Mass F u))} {R₀ : U →L[ℝ] U}
    {J : (Cell (χ.width N) → U) →L[ℝ] Pressure.Grid.Body (χ.width N) ha (Carrier.Common (Network.Flow.Slot.Mass F u))}
    {T : ∀ i : Fin N, Pressure.Grid.Body (χ.width (N-i.val)) ha (Carrier.Common (Network.Flow.Slot.Mass F u)) →L[ℝ]
      Pressure.Grid.Body (χ.width (N-i.succ.val)) ha (Carrier.Common (Network.Flow.Slot.Mass F u))}
    {f : Tower.Course I V W} {v : I} (d : Segment χ N N c ρ τ)
    (q : Solution ha d.path (χ.center N) (split o hε) A J T f v k H K σ e 1 R R₀)

variable {a₀ : Schedule} {P : Prefix a₀} {Q : FieldLaw 2}
    {w : Pressure.Tower (fun i => Pressure.Grid.Body (χ.width (N-i)) ha (Carrier.Common (Network.Flow.Slot.Mass F u))) N a₀.r P.C a₀.L}
    {Y : Type} [Fintype Y] {O : Atlas.Instrument χ Y}
    (h : Pressure.Micro (P := P) (Cell (χ.width N) → U) w (O.grid N) Q)
    (hs : h.sign = Projection.bundle (fun _ => R₀))
    (ht : ∀ i, w.sign i = each (canvas (χ.width (N-i)) ha) R)
    (hd : ∀ i : Fin N, w.D i.val 0 = T i)
    (r : Pressure.Route.Reflection h)
    (hl : r.low = Orientation.low (χ.width N) U)
    (hf : ∀ i, r.field i =
      (Pressure.Grid.Orbit.spatial (χ.width (N-i)) ha (Network.Flow.Slot.Mass F u)).isometry)

include q hs ht hd hl hf in
theorem neutral (hb : a₀.b = (χ.b:ℝ)) (hσ : a₀.σ = σ) :
    Pressure.Route.NeutralLift h r J (4*K^2) e := by
  let V₀ := fun i : Fin (N+1) => (field ha q.companion q.bound q.room (d.path.n i)).V
  refine ⟨V₀,inferInstance,inferInstance,inferInstance,V,inferInstance,inferInstance,
    inferInstance,q.system,q.route d h hs ht hd,q.action d,
    q.respects d h hs ht hd r hl hf,?_,q.check.error⟩
  rw [Pressure.Schedule.ρ,hb,hσ]
  exact q.check.control

end Solution

end Chamber

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
