module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Local.Trajectory
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Scalar.Direction.Ray
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Scalar.Direction.Partial

/-! Use the full parameter map inside a single analytic layer and restrict it to straight lines after evaluating the activity. -/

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

open ContinuousLinearMap (fst snd)

variable (h₀ : curve 0 = X₀.base) (ha : AnalyticAt ℝ curve 0)

include ha in
theorem analytic (v : V) : AnalyticAt ℝ (path v) 0 := by
  let A := (ContinuousLinearMap.id ℝ ℝ).smulRight (e v)
  have hx : AnalyticAt ℝ curve (A 0) := by rw [map_zero]; exact ha
  exact hx.comp (A.analyticAt 0)

def pair {n : ℕ} (x : B) : E₀ →L[ℝ] Bundle.Pair X₀.F u r :=
  Bundle.duplicate X₀.F u r (X₀.arc n (curve x))

include h₀ ha

theorem pair_analytic : AnalyticAt ℝ (pair (r := r) (n := n) X₀ curve) 0 := by
  have hh : AnalyticAt ℝ (X₀.arc n) (curve 0) := by rw [h₀]; exact X₀.arc_analytic n
  have hf := hh.comp ha
  exact analyticAt_const.add (Slot.analytic_comp analyticAt_const (Slot.analytic_comp
    (((Bundle.repeatL (Slot.Mass X₀.F u)).analyticAt _).comp hf) analyticAt_const))

theorem all_analytic :
    AnalyticAt ℝ (fun x : B × E₀ =>
      (Draw.expansion g η hp).series.run 0 (pair (n := n) X₀ curve x.1 x.2)) 0 := by
  let G := Bundle.Pair X₀.F u r
  let f : B → E₀ →L[ℝ] G := pair (n := n) X₀ curve
  have hf : AnalyticAt ℝ f ((fst ℝ B E₀) 0) := pair_analytic X₀ curve h₀ ha
  have h : AnalyticAt ℝ (fun y : B × E₀ => f y.1 y.2) 0 :=
    ((ContinuousLinearMap.id ℝ (E₀ →L[ℝ] G)).analyticAt_bilinear _).comp
      ((hf.comp ((fst ℝ B E₀).analyticAt 0)).prod ((snd ℝ B E₀).analyticAt 0))
  let h₁ := fun y : B × E₀ => ((0:ℝ),f y.1 y.2)
  have ht : AnalyticAt ℝ (Function.uncurry (Draw.expansion g η hp).series.run) (h₁ 0) := by
    change AnalyticAt ℝ _ ((0:ℝ),f 0 0)
    rw [map_zero]
    exact (Draw.expansion g η hp).series.expansion.analyticAt
  exact ht.comp (show AnalyticAt ℝ h₁ 0 from (analyticAt_const (v := (0:ℝ))).prod h)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Draw.Local.Direction
end
