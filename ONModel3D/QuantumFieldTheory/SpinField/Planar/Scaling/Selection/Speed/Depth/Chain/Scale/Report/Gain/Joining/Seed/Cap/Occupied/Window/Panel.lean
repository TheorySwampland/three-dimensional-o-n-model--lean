module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Window.Actual
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Spatial.Weight

/-! Read the original panel and its two retained copies at the very same input vector, box and order mask. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Window

open Finset MeasureTheory Critical Reference
open Network Network.Flow
open Network.Eliminate (low)
open Calibration.High (Supply)
open Recovery.Letter (Word)
open Recovery.Layer.Match
open Equator.Rigid (normalizedLaw)
open Translation.Placement (Index Decoder tests Outer install)
open Recovery.Smooth.Exterior.Ball (values)
open Acceleration.Euclidean (Program Inputs tilt)
open Acceleration.Menu (Column Signal)
open Turn.Draw.Local (Panel)
open scoped Classical

variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {Q : FieldLaw 2} {Δ p d u r : ℝ} {η θ : Wide} [FiniteDimensional ℝ (low Q Δ p)]
    {X : Supply κ Q Δ p d u η}
    {M a m n : ℕ} {H δ q P D C σ T : ℝ}
    {j i b k : ℕ} {A : Type} [Fintype A]
    {s : Signal A X.F u Δ σ} {h : Slot.Room X.F u θ (X.F.ratio.val^3)}
    {hw : η.val ≤ θ.val}
    {z : Column X s h hw r m j i b k C T}
    {g : Acceleration.Cluster.Scheme X.F u r H δ m a}
    {o : Program X.F r H δ η θ C}
    {hp : Acceleration.Cluster.Paid X.F η a m H ((X.F.ratio.val^(a+n))^(3-d)) q}
    {curve : ℝ → Table.Map X.F.Tone}
    (Y : Panel X z g o hp curve M P D) {t ε D₀ : ℝ}
    [MeasurableSpace A] [MeasurableSingletonClass A]
    {W : Reader (Word A m)} {K N h₀ : ℕ} {v : Site} {R : ℕ}
    (c : Inputs o) (e : ℕ → Bool)

set_option synthInstance.maxHeartbeats 190000
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1800000
set_option maxRecDepth 6144

local notation "base₀" => W.sensor.draw (normalizedLaw Q)
local notation "T₀" => Y.trial base₀ (box N) c e
local notation "v₀" => Y.vector e t (c,some (box N))
local notation "w₀" => tilt X z (v₀)

theorem panel (ht : Y.Controlled t) (hd : (T₀).Disk ε D₀) (he : |t| < ε)
    (hΔ : Stress.ConformalLaw Q Δ) (hP : Sphere.Positive Q Δ)
    (dec : Decoder Index (Word A m)) (hdec : ∀ ω, dec.law (values tests ω) = W.law ω)
    (outer : Outer (normalizedLaw Q) W h₀ N (T₀).zone)
    (hk : 2 ≤ K) {U : Sensor (Probe → ℝ) (Word A m)}
    (hu : Restores U (install outer) (T₀) Δ v R K) :
    ((T₀).partition t).re = single dec (normalizedLaw Q) (box N) (w₀) ∧
    ((two U doubled (T₀) (normalizedLaw Q) Δ (saved (T₀) v R K)).partition t).re =
      paired dec (normalizedLaw Q) Δ R v hk (saved (T₀) v R K) (w₀) := by
  have hcost : ∀ x ∈ (T₀).zone, ∀ y, (1+(T₀).u x y t).re = (w₀) x y :=
    Y.chart_weight ht base₀ (box N) c e
  exact ⟨original dec (hd.positive he) hdec rfl hcost,
    actual dec hP hΔ (hd.positive he) hdec outer (fun _ h => h) hk hu hcost⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Window
end
