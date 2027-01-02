module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Align.Order
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Ray
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Window

/-! Calibrate the measured row at every finite order before taking any limit. The other detector has an invertible first coefficient at all sufficiently late visits. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Align

open Filter Finset Module Reference Meet Actual
open Meet.Posterior Meet.Resolvent Meet.Trajectory
open Selection.Path Selection.Path.Series
open scoped Topology Ring Classical

variable {A X ι : Type} [Fintype A] [Nonempty A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [Fintype ι]
    {g l : Filter ℕ} {m : ℕ} {K : Channel m A} {q : Letters A}
    {Z : ℕ → ℤ → Letters A} {b : Module.Basis ι ℝ X} {D : Detector A X}
    {p : Letter.Pattern A → MvPowerSeries ι ℝ} {S : ℕ → ℕ}
    {G : ∀ s, ℕ → X → Reverse.Row A (S s)}
    {Z₀ : ∀ s i, Reading.Sample (Test.tests A) (Z s i)}
    {R : ℕ → FormalMultilinearSeries ℝ X (Sequence (X × Test.Dual A))}
    {w J : ℕ → ℝ}

theorem calibrated (ha : Ray.Aligned g Z b D p G) (n : ℕ) :
    ∀ᶠ s in g, Through n ((measured_rows G s).forward D) (FormalMultilinearSeries.id ℝ X 0) := by
  obtain ⟨N,hN,hs,hc⟩ := ha.calibrated
  refine eventual_through (P := fun s => (measured_rows G s).forward D)
    (Q := fun _ => FormalMultilinearSeries.id ℝ X 0) (fun k v => ?_) n
  cases k with
  | zero =>
    filter_upwards with s
    rw [Row.forward_zero,_root_.zero_apply,FormalMultilinearSeries.id_apply_zero]
  | succ k =>
    filter_upwards [ha.priced.unit k,ha.graded k,hc k] with s hu hg ht
    rw [Row.forward,ContinuousLinearMap.compFormalMultilinearSeries_apply',measured_rows,
      Ray.terms _ _ hu]
    exact Ray.calibrated _ _ _ _ _ hg ht (Nat.succ_pos _) v

theorem reversible [g.NeBot] [DecidableEq ι] (ha : Ray.Aligned g Z b D p G)
    (e : Letter.Experiment K b D p q) :
    ∀ᶠ s in g, IsUnit (first ((measured_rows G s).forward (D.pull K))) := by
  obtain ⟨r,hr,_,ht,_⟩ := ha.stationary e (directions X)
  let L := (Test.tests A).cylinders.operator (D.pull K)
  let H := ContinuousLinearMap.compL ℝ X (Test.Dual A) X L
  have hu : H (first r.terms) = 1 :=
    ContinuousLinearMap.ext fun x => ht x
  have h := (H.continuous.tendsto _).comp hr.linear
  rw [hu] at h
  exact h.eventually (Units.isOpen.mem_nhds isUnit_one)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Align
end
