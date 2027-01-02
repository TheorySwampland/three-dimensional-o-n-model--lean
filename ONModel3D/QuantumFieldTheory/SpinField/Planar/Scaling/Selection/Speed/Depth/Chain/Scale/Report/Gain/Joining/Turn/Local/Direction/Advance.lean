module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Local.Direction.Line

/-! All direction-dependent layers share the derivative of the zero slice and have a common cover on the index of directions and finite domains. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Draw.Local.Direction

open Filter Acceleration Network Network.Flow
open Acceleration.Euclidean (Program Inputs seriesAt seed tilt tilt_bound BlockDepth Operations)
open Network.Eliminate (low)
open Calibration.High (Supply)
open Acceleration.Menu (Column Signal)
open Acceleration.Bundle (Activity Sheet)
open Lag (Collar)
open scoped Classical Topology NNReal ENNReal

variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {Q : FieldLaw 2} {Δ p d u r H δ q C T σ P D : ℝ}
    [FiniteDimensional ℝ (low Q Δ p)] {η θ : Wide}
    {M a m n j i b k : ℕ} {A : Type} [Fintype A]
    (X₀ : Supply κ Q Δ p d u η)
    {s : Signal A X₀.F u Δ σ} {h : Slot.Room X₀.F u θ (X₀.F.ratio.val^3)}
    {hw : η.val ≤ θ.val}
    (z : Column X₀ s h hw r m j i b k C T)
    (g : Acceleration.Cluster.Scheme X₀.F u r H δ m a)
    (hp : Acceleration.Cluster.Paid X₀.F η a m H ((X₀.F.ratio.val^(a+n))^(3-d)) q)
    {B V : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
    (e : V → B) (curve : B → Table.Map X₀.F.Tone)
    (o : V → Operations X₀.F r H δ η θ C)

local notation "F₀" => Sheet Site (low Q Δ p)
local notation "E₀" => Activity X₀.F u r
local notation "I₀" => Unit × Option (Finset Site)
local notation "path" => fun (v : V) (t : ℝ) => curve (t • e v)

set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 1200000

theorem advance_cover (he : ∀ v, ‖e v‖ ≤ 1)
    (h₀ : curve 0 = X₀.base) (ha : AnalyticAt ℝ curve 0) :
    Nonempty (Scalar.Cover (fun k : V × I₀ => Draw.advance X₀ g hp (path k.1))) := by
  obtain ⟨p⟩ := Scalar.Direction.rays e he (all_analytic X₀ g hp curve h₀ ha)
  exact Scalar.Direction.reindex p (fun k : V × I₀ => k.1)

theorem same (h₀ : curve 0 = X₀.base) (ha : AnalyticAt ℝ curve 0)
    (v v₀ : V) (x : E₀) :
    fderiv ℝ (Function.uncurry (Draw.advance X₀ g hp (path v))) 0 (0,x) =
      fderiv ℝ (Function.uncurry (Draw.advance X₀ g hp (path v₀))) 0 (0,x) := by
  have hbase (w : V) : path w 0 = X₀.base := by simp [h₀]
  refine Scalar.Direction.same_partial
    (Draw.advance_analytic X₀ g hp _ (hbase v) (analytic X₀ e curve ha v))
    (Draw.advance_analytic X₀ g hp _ (hbase v₀) (analytic X₀ e curve ha v₀)) ?_ x
  intro y
  simp only [Draw.advance,Multi.substitute,Bundle.prepare,zero_smul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Draw.Local.Direction
end
