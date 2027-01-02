module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Chamber.Solution.Route
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Letter.Component
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Route.Letters

/-! The original discounted detector reads the odd input one cell at a time.
Its price and reflection are unchanged by the inclusion. -/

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

variable {χ : Resolution} {N m : ℕ} {c τ : ℝ}
    {V E W I : Type}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    {a k σ e K H α : ℝ} {ha : 0 ≤ a}
    {o : Projection.Section E (State W (sheet (-1)))}
    {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {Q : FieldLaw 2} {Δ p d₀ u σ₀ : ℝ} {η : Wide}
    [FiniteDimensional ℝ (Network.Eliminate.low Q Δ p)] {F : Frame κ} {M : Model F}
    {X : Supply κ Q Δ p d₀ u η} {kit : Atlas.Column.Kit X.F u Δ η}
    {t : Atlas.Column.Selected X kit} {sp : Spectrum Q Δ}
    {A : V →L[ℝ] Network.Eliminate.low Q Δ p} {R : E →L[ℝ] E} {R₀ : Network.Eliminate.low Q Δ p →L[ℝ] Network.Eliminate.low Q Δ p}
    {J : (Cell (χ.width N) → Network.Eliminate.low Q Δ p) →L[ℝ] Pressure.Grid.Body (χ.width N) ha E}
    {T : ∀ i : Fin m, Pressure.Grid.Body (χ.width (N-i.val)) ha E →L[ℝ]
      Pressure.Grid.Body (χ.width (N-i.succ.val)) ha E}
    {f : Tower.Course I V W} {v : I} (d : Segment χ N m c (χ.radius N) τ)
    (q : Solution ha d.path (χ.center N) o A J T f v k H K σ e α R R₀)

variable {a₀ : Schedule} {P : Prefix a₀} {Q₀ : FieldLaw 2}
    {w : Pressure.Tower (fun i => Pressure.Grid.Body (χ.width (N-i)) ha E) N a₀.r P.C a₀.L}
    {O : Atlas.Instrument χ (Atlas.Column.Index Q Δ p)}
    (h : Pressure.Micro (P := P) (Cell (χ.width N) → Network.Eliminate.low Q Δ p) w (O.grid N) Q₀)
    (hs : h.sign = Projection.bundle (fun _ => R₀))
    (ht : ∀ i, w.sign i = each (canvas (χ.width (N-i)) ha) R)
    (hd : ∀ i : Fin m, w.D i.val 0 = T i)

def letters (j : SeedPair M sp t σ₀) (ℓ : ℕ)
    (hr : h.read = Coupling.Letter.read j ℓ χ N) :
    Pressure.Route.Letters (q.route d h hs ht hd) (q.action d) (Coupling.Letter.fee j ℓ) τ where
  column := Coupling.Letter.component j ℓ χ N A
  price := Coupling.Letter.component_bound j ℓ χ N A q.cost
  z := id
  x := Atlas.number (χ.width N)
  shift i l := by
    rw [q.check.weights]
    change Projection.rate (χ.width N) τ (χ.radius N) (χ.center N l)
      (Atlas.number (χ.width N) i) = Pressure.shift χ τ N i l
    rw [Projection.rate,Pressure.shift,mul_div_assoc]
    rfl
  entry i a := ⟨(Coupling.Letter.amount j ℓ a).comp A,fun _ => rfl⟩
  original i a y := by
    rw [hr]
    exact Coupling.Letter.component_eq j ℓ χ N A y i a
  symmetry i a y := by
    change Coupling.Letter.component j ℓ χ N A (χ.pair N i) a
      (Orientation.low (χ.width N) V y) = _
    rw [Coupling.Letter.component_mirror]
    exact congrArg (Coupling.Letter.component j ℓ χ N A i a)
      (Orientation.twice (χ.width N) V y)

end Solution

end Chamber

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
