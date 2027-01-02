module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Actual.Channel.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Chamber.Solution.Reflection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Chamber.Solution.Weight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Chamber.Solution.Letters

/-! Use the original labels and exponential weights on the first signed steps. -/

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

open Network Network.Flow
open Calibration.High (Supply)
open Registration (Model)
open Footprint (SeedPair)

variable {χ : Resolution} {N : ℕ} {c τ : ℝ}
    {V W I : Type}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    {a k σ e K H α : ℝ} {ha : 0 ≤ a}
    {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {Q : FieldLaw 2} {Δ p d₀ u σ₀ : ℝ} {η : Wide}
    [FiniteDimensional ℝ (Network.Eliminate.low Q Δ p)] {F : Frame κ} {M : Model F}
    {X : Supply κ Q Δ p d₀ u η} {kit : Atlas.Column.Kit X.F u Δ η}
    {t : Atlas.Column.Selected X kit} {sp : Spectrum Q Δ}
    {o : Projection.Section (Network.Flow.Slot.Mass X.F u) W} {hε : (-1:ℝ)^2 = 1}
    {A : V →L[ℝ] (Network.Eliminate.low Q Δ p)} {R : (Carrier.Common (Network.Flow.Slot.Mass X.F u)) →L[ℝ] (Carrier.Common (Network.Flow.Slot.Mass X.F u))} {R₀ : (Network.Eliminate.low Q Δ p) →L[ℝ] (Network.Eliminate.low Q Δ p)}
    {J : (Cell (χ.width N) → (Network.Eliminate.low Q Δ p)) →L[ℝ] Pressure.Grid.Body (χ.width N) ha (Carrier.Common (Network.Flow.Slot.Mass X.F u))}
    {T : ∀ i : Fin (stop χ.k N), Pressure.Grid.Body (χ.width (N-i.val)) ha (Carrier.Common (Network.Flow.Slot.Mass X.F u)) →L[ℝ]
      Pressure.Grid.Body (χ.width (N-i.succ.val)) ha (Carrier.Common (Network.Flow.Slot.Mass X.F u))}
    {f : Tower.Course I V W} {v : I} (d : Segment χ N (stop χ.k N) c (χ.radius N) τ)
    (q : Solution ha d.path (χ.center N) (split o hε) A J T f v k H K σ e α R R₀)

variable {a₀ : Schedule} {P : Prefix a₀} {Q₀ : FieldLaw 2}
    {w : Pressure.Tower (fun i => Pressure.Grid.Body (χ.width (N-i)) ha (Carrier.Common (Network.Flow.Slot.Mass X.F u))) N a₀.r P.C a₀.L}
    {O : Atlas.Instrument χ (Atlas.Column.Index Q Δ p)}
    (h : Pressure.Micro (P := P) (Cell (χ.width N) → (Network.Eliminate.low Q Δ p)) w (O.grid N) Q₀)
    (hs : h.sign = Projection.bundle (fun _ => R₀))
    (ht : ∀ i, w.sign i = each (canvas (χ.width (N-i)) ha) R)
    (hd : ∀ i : Fin (stop χ.k N), w.D i.val 0 = T i)
    (r : Pressure.Route.Reflection h)
    (hl : r.low = Orientation.low (χ.width N) (Network.Eliminate.low Q Δ p))
    (hf : ∀ i, r.field i =
      (Pressure.Grid.Orbit.spatial (χ.width (N-i)) ha (Network.Flow.Slot.Mass X.F u)).isometry)

include q hs ht hd hl hf in
theorem magnetic (j : SeedPair M sp t σ₀) (ℓ : ℕ)
    (hr : h.read = Coupling.Letter.read j ℓ χ N)
    (hb : a₀.b = (χ.b:ℝ)) (hσ : a₀.σ = σ) :
    Pressure.Route.MagneticLift h r J (stop χ.k N) (4*K^2) e α (Coupling.Letter.fee j ℓ) τ
      (fun l => Reference.Locality.weight (V := fun _ => Network.Eliminate.low Q Δ p)
        (Projection.rate (χ.width N) τ (χ.radius N) (χ.center N l)))
      (fun l i => Pressure.Grid.Terms.weight (χ.width (N-i)) ha
        (Carrier.Common (Network.Flow.Slot.Mass X.F u)) τ (χ.radius N) (χ.center N l)) := by
  let V₀ := fun i : Fin (stop χ.k N+1) =>
    (field ha q.companion q.bound q.room (d.path.n i)).V
  refine ⟨V₀,inferInstance,inferInstance,inferInstance,V,inferInstance,inferInstance,
    inferInstance,q.system,q.route d h hs ht hd,q.action d,
    q.respects d h hs ht hd r hl hf,?_,q.check.error,q.weights d h hs ht hd,
    q.letters d h hs ht hd j ℓ hr,rfl⟩
  rw [Pressure.Schedule.ρ,hb,hσ]
  exact q.check.control

end Solution

end Chamber

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
