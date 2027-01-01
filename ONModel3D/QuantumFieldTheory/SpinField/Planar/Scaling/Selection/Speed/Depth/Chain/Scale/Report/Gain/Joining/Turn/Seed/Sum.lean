module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Add
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Flat.Expansion

/-! Coefficientwise covariance passes to the full initial activity.
A kernel of a continuous linear map handles the totalized infinite sum. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Seed

open Finset
open scoped Classical

open Network Network.Flow Acceleration Acceleration.Start
open Letter.Period.Magnetic (N)
open Letter.Period.Magnetic.Initial (Tested)
open Mark.Tree (nodes)
open Mark.Orbit (polarity)
open Recovery.Letter.Restart.Symmetry (Group3 site)
open Calibration.Symmetry.Cube (item)
open Slot (price)
open Support (Fiber)

variable {κ : Type} {F : Frame κ} {u r B : ℝ} {η θ a : Wide}
    {X Y : Finset Site} {g : Group3}
    {n k : ℕ}

open Acceleration.Bundle (Activity view Expansion)
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {A : ℝ}

theorem balanced_sum {b : ℕ → Activity F u r} (h : ∀ i, Balanced η A (b i)) :
    Balanced η A (∑' i, b i) := by
  intro g X Y e L R hL hR he
  let φ := L.comp (view F u r A X) - R.comp (view F u r A Y)
  have hh (i) : b i ∈ LinearMap.ker φ.toLinearMap :=
    LinearMap.mem_ker.mpr (sub_eq_zero.mpr (h i g X Y e L R hL hR he))
  have hc : IsClosed (LinearMap.ker φ.toLinearMap : Set (Activity F u r)) :=
    isClosed_eq φ.continuous continuous_const
  exact sub_eq_zero.mp (LinearMap.mem_ker.mp (tsum_mem hc hh))

theorem expansion (p : Expansion F u r A V) (t : ℝ) (v : V)
    (he : ∀ n (g : Group3) (X Y : Finset Site), X.image (site g.1) = Y → X.Nonempty →
      Paired η g (p.terms X n (fun _ => (t,v))) (p.terms Y n (fun _ => (t,v)))) :
    Balanced η A (p.series.run t v) := by
  rw [Multi.Series.run,FormalMultilinearSeries.sum]
  refine balanced_sum fun n g X Y e => ?_
  rcases X.eq_empty_or_nonempty with rfl|hx
  · subst Y
    simp [view]
    exact paired_zero
  have hy : Y.Nonempty := e ▸ hx.image _
  rw [p.reading hx,p.reading hy]
  exact he _ _ _ _ e hx

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Seed
end
