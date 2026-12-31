module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage.Cover.Route
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Supply

/-! Stationary annular estimates for every link of the calibrated
private route. The order of the two limits is fixed by the trial. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage.Cover

open Filter MeasureTheory Reference Carrier
open Meet.Terminal (rule)
open UniqueCFT.Report (Law)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter (Word)
open Recovery.Letter.Restart.Symmetry (Group3)
open History (Stage)
open Carrier.Balance (Book)
open StatisticalMechanics NonGaussian
open Carrier.Contact (Words)
open scoped Topology
open scoped Classical

variable {A U : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype U] [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {m j j₀ L₀ N : ℕ} {K : Channel (width m) A} {hc : Meet.Mixing.Interior K}
    {r : Tier.Route A (Word A m)} {J : Word A m → Law U} {b : U → A}
    {G : Book (Word A m) U} {s : List (Stage (Word A m × U))} {t : Carrier.Balance.Track A r J b G}
    {β : Group3 →* Equiv.Perm A} {q : Letters A} {p : Letters (Word A m)}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {ι : Type} {l : Filter ι}
    {κ₀ κ δ d E H : ℝ} {z : Calibration.Series β hc N H} {f : Experiment.Family ι A ν m}

set_option maxRecDepth 4096 in
set_option maxHeartbeats 900000 in
theorem actual [l.NeBot] (h : Experiment.Supply l f t z s j₀ j L₀ κ₀ κ δ d E p)
    (hm : 1 ≤ m) (hN : 0 < N) (hc' : Canonical A r J s)
    (hq : Trace.Strict q) (hw : Words atTop h.process.law q)
    (hs : ∀ i, Screen l (fun u => Growth.Private.frame t i (f.trial t u) (f.record t u))
      s L₀ d E) : Passage.covers r q d (price L₀ d E) := by
  have hu (w : Word A m) (y : A) :
      Tendsto (fun i => (rule (z.interior i) 0 w).mass y) atTop (𝓝 ((r.kernel w).mass y)) := by
    rw [h.budget.matchRule]
    exact z.approaches hm hN w y
  have hv := History.retarget_limit (J := fun i => rule (z.interior i) 0) t hu
  refine hc'.covers h.budget.rate hq (limit (hq := h.process.strict)
    (H := fun i => History.retarget t (rule (z.interior i) 0)) hw hv ?_)
  exact .of_forall fun i => (hs i).history (h.evolution.path.aligned i)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage.Cover
end
