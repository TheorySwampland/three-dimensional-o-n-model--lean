module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Label
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Local.Taylor
import Mathlib.Analysis.Analytic.IsolatedZeros

/-! An accumulating set of physical parameters suffices for all
coefficients at any recentering whose disk still contains zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Column

open Finset
open scoped Classical

open MeasureTheory Network Network.Flow
open Letter.Period.Magnetic (N)
open Mark.Tree (nodes)
open Mark.Orbit (polarity)
open Recovery.Letter.Restart.Symmetry (Group3)
open Calibration.Symmetry
open Slot (Local Mass price)

variable {κ : Type} {F : Frame κ} {u : ℝ} {η : Wide} {g : Group3}

open Filter
open Acceleration.Start.Local (Coefficients)
open scoped Topology NNReal

variable {M t : ℝ} {s : ℝ≥0} {d : Coefficients F M}
    {f : ℝ → Coefficients.Values F} {ι : Type*} {l : Filter ι} [l.NeBot] {x : ι → ℝ}

theorem identity (hd : d.Taylor f s t) (ht : ‖t‖ < (s:ℝ))
    (hx : Tendsto x l (𝓝[≠] 0)) (L R : Coefficients.Values F →L[ℝ] ℝ)
    (he : ∀ᶠ i in l, L (f (x i)) = R (f (x i))) (j : ℕ) :
    L (d.pair j) = R (d.pair j) := by
  obtain ⟨p,hp,hh⟩ := hd
  have hL := L.comp_hasFPowerSeriesOnBall hp
  have hR := R.comp_hasFPowerSeriesOnBall hp
  have a := hL.analyticOnNhd
  have b := hR.analyticOnNhd
  rw [Metric.eball_coe] at a b
  have hz : (0:ℝ) ∈ Metric.ball t (s:ℝ) := by rwa [Metric.mem_ball,dist_zero_left]
  have ha : ∃ᶠ u in 𝓝[≠] (0:ℝ), (L ∘ f) u = (R ∘ f) u := hx.frequently he.frequently
  have h := a.eqOn_of_preconnected_of_frequently_eq b (convex_ball _ _).isPreconnected hz ha
  have h' : ∀ᶠ u in 𝓝 t, (L ∘ f) u = (R ∘ f) u :=
    Filter.mem_of_superset (Metric.ball_mem_nhds t ((norm_nonneg t).trans_lt ht)) h
  have hq := hL.hasFPowerSeriesAt.eq_formalMultilinearSeries_of_eventually hR.hasFPowerSeriesAt h'
  rw [hh]
  exact congrArg (fun q : FormalMultilinearSeries ℝ ℝ ℝ => q.coeff j) hq

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Column
end
