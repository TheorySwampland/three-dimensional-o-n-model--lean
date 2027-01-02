module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Whitney.Signal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Whitney.Forward
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Align.Pin

/-! The local update has derivative tending to the identity. This limit comes from the calibrated stationary row in the measured detector coordinates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney

set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

open Filter Finset Asymptotics Reference
open Meet (PositiveScale window depth)
open Meet.Reading (positive)
open Actual.Reverse (lift)
open Actual.Window (evaluate)
open Actual.Overlap (readout)
open Actual.Update (average)
open Actual.Residual (unitScale)
open Chain.Scale.Report (layers)
open scoped Classical Topology

variable {A X : Type} [Fintype A] [Nonempty A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {l g : Filter ℕ} {w : ℕ → ℝ} {κ : ℝ} {D : Detector A X}
    {Z : ℕ → Letters A} {hκ : 0 < κ} {hz : ∀ s, Lower (Z s) κ}
    {G : ℕ → Actual.Row (Actual.Test.tests A) X}
    {s t k n N r B : ℕ} {x : X}

open Actual (measured_rows)
open Actual.Test (tests Dual)
open Meet (jet)
open Meet.Detection (signal signal_jet)
open Meet.Reading (Tests project)
open Meet.Trajectory (layer)
open Meet.Posterior (Base first)
open Meet.Resolvent (Sequence)
open Meet.Green (observe_jet)
open Selection.Path.Series (Family)
open Actual.Window (direction)
open PowerSeries WordJet

variable {S : Finset Site} {b : Base ℕ X (Dual A)}
    {R : Family ℕ X (Sequence (X × Dual A))} {i : ℤ}

open Meet (BoundedCoeff)
open Meet.Trajectory (Growth Position)
open Selection.Path (origin bounded_reindex)
open Selection.Path.Series (bounded_linear origin_deriv)
open Meet.Green (Controlled Slow)
open Actual.Window (functional)
open Actual.Reverse (Test)

variable {K : Channel n A} {J : ℕ → ℝ}
    {z y : ℕ → X} {j : ℕ → ℤ} {τ : ℕ → ℕ} {H : Family ℕ X X}

variable [FiniteDimensional ℝ X]
    {ι : Type} [Fintype ι] [DecidableEq ι] {e : Module.Basis ι ℝ X}
    {p : Letter.Pattern A → MvPowerSeries ι ℝ} {q : Letters A}
    {S₀ : ℕ → ℕ} {F : ∀ s, ℕ → X → Actual.Reverse.Row A (S₀ s)}

def transfer (G : ℕ → Actual.Row (tests A) X) (E : Detector A X) : Family ℕ X X :=
  fun s => (G s).forward E

theorem linear [l.NeBot] (ha : Actual.Ray.Aligned l (layers Z) e D p F)
    (he : Letter.Experiment K e D p q) :
    BoundedCoeff l (transfer (measured_rows F) (D.pull K)) ∧
      Tendsto (fun s => first (transfer (measured_rows F) (D.pull K) s)) l (𝓝 1) := by
  obtain ⟨u,hu,_,ht,_⟩ := ha.stationary he (Actual.directions X)
  let L := (tests A).cylinders.operator (D.pull K)
  let H := ContinuousLinearMap.compL ℝ X (Dual A) X L
  have hh : H (first u.terms) = 1 := ContinuousLinearMap.ext fun x => ht x
  have h := (H.continuous.tendsto _).comp hu.linear
  rw [hh] at h
  exact ⟨bounded_linear L hu.bounded,h⟩

omit [FiniteDimensional ℝ X] in
theorem tail_linear (h : Tendsto (fun s => first (H s)) l (𝓝 1)) :
    Tendsto (fun s => origin (H s - FormalMultilinearSeries.id ℝ X 0).derivSeries) l
      (𝓝 0) := by
  have ht := h.sub_const 1
  rw [sub_self] at ht
  refine ht.congr fun s => ?_
  ext x
  rw [_root_.sub_apply,origin_deriv,FormalMultilinearSeries.sub_apply,
    _root_.sub_apply]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney
end
