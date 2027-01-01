module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Origin.Direction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Ray

/-! The returning row has the stationary tangent for both detectors, with the calibrated reference series fixed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Origin

open Filter Reference Meet Actual
open Meet.Posterior Meet.Resolvent
open scoped Classical Topology

variable {A X ι : Type} [Fintype A] [Nonempty A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [Fintype ι] [DecidableEq ι]
    {g : Filter ℕ} [g.NeBot] {k : ℕ} {K : Channel k A} {q : Letters A}
    {Z : ℕ → ℤ → Letters A} {b : Module.Basis ι ℝ X} {D : Detector A X}
    {p : Letter.Pattern A → MvPowerSeries ι ℝ} {S : ℕ → ℕ}
    {G : ∀ s, ℕ → X → Reverse.Row A (S s)} {r : Row (Test.tests A) X}
    {n : ℕ → ℕ} {Q : Reading.Sample (Test.tests A) q}
    {Z₀ : ∀ s j, Reading.Sample (Test.tests A) (Z s j)}
    {t : Base ℕ X (Test.Dual A)}
    {R : ℕ → FormalMultilinearSeries ℝ X (Sequence (X × Test.Dual A))}

set_option maxHeartbeats 1200000 in
theorem returning (ha : Ray.Aligned g Z b D p G) (e : Letter.Experiment K b D p q)
    (hh : Row.Returns g (measured_rows G) r)
    (h : Layer.Word.Approach g n t Z₀ (r.forward (D.pull K)) (r.posterior Q.law) Q Q.law)
    (hr : Compare.Response g n t (Test.tests A).mass ((Test.tests A).cylinders.operator D) R)
    (hn : Tendsto n g atTop) (j : ℤ) (y : X) :
    Tendsto (fun s => Window.direction R (fun _ => j) s 1 (fun _ => y)) g (𝓝 y) := by
  obtain ⟨r',hh',hd,hs,_⟩ := ha.stationary e (directions X)
  have he : r.terms = r'.terms := by
    funext n
    cases n with
    | zero => rw [r.zero,r'.zero]
    | succ k =>
      apply ContinuousMultilinearMap.ext
      exact fun x => tendsto_nhds_unique (hh.limit k x) (hh'.limit k x)
  refine direction h hr hn ?_ ?_ j y
  · rw [Row.forward,he]
    exact hd
  intro x
  rw [Row.forward,he]
  exact hs x

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Origin
end
