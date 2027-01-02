module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Local.Direction.Advance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Euclidean.Radius

/-! One coefficient bound covers the actual constant insertion programs and all their finite restrictions. -/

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

local notation "start" => fun k : V × I₀ =>
  localSeed X₀ z g (Euclidean.constant (o (Prod.fst k))) (Acceleration.Cluster.Budget.one hp) (Prod.snd k)
local notation "next₀" => fun v : V => Draw.advance X₀ g hp (path v)
local notation "Y₀" => fun v : V =>
  Panel X₀ z g (Euclidean.constant (o v)) hp (path v) M P D

include hp in
theorem seed_cover {K : ℝ} (v₀ : V) (hK : ∀ v, (o v).bound = K) :
    Nonempty (Scalar.Cover start) := by
  let f (v : V) := seed X₀ z g (o v) hp.one
  have hx (v : V) : (f v).rate = (f v₀).rate :=
    Euclidean.seed_rate X₀ z g (o v₀) hp.one ((hK v).trans (hK v₀).symm)
  have h₁ (v : V) (k : ℕ) :
      ‖(f v).series.terms k‖ ≤ (f v₀).rate^k := by
    rw [← hx v]
    exact (f v).coefficient_bound k
  obtain ⟨p⟩ := Scalar.uniform (fun v => (f v).series) (f v₀).scale h₁
  obtain ⟨q⟩ := projected_cover p (injection X₀ z)
    (projection X₀.F u r) projection_norm
  exact Scalar.Direction.reindex q (fun k : V × I₀ => (k.1,k.2.2))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Draw.Local.Direction
end
