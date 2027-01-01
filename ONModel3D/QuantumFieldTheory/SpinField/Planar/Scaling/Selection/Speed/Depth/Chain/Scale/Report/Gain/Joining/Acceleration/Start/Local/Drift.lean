module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Local.Readout

/-! The simultaneous readout follows from the two word tables.
No invariance of the moving direction is required. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Local

open Network Network.Flow MeasureTheory
open Letter.Period.Magnetic (N)
open Support (Fiber)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u r U T b : ℝ} {X : Finset Site}

open Coefficients (Values)
open Filter
open scoped Topology

variable {G : Frame κ} {c : ℝ} {η μ θ : Wide} {o : F.Tables} {q : G.Tables}
    {V W : Flow.Family → ℝ} {x : ℝ → Table.Map F.Tone} {y : ℝ → Table.Map G.Tone}

variable {ι : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {R : ℕ} {P : Tuning κ}
    (s : F.Solvable ι P R o V) (h : Slot.Room F u θ (F.ratio.val^3))
    (p : Slot.Placement F u) (S : (ι → ℝ) →L[ℝ] κ → ℝ)

theorem Repricing.readout (e : Repricing F G c θ o q x y) (data : s.PeriodData)
    (v : ℝ → Fin R → ℝ) (hv : AnalyticAt ℝ v 0) :
    ∃ f : ℝ → Values G, PeriodReadout s h p S G q c x y v f := by
  let z := lifted (θ := θ) s S x v
  have hz : AnalyticAt ℝ z 0 := lifted_analytic s S e.left e.first hv
  have h₁ := ((amplitude G).analyticAt _).comp hz
  have h₂ := weights_analytic h p o e.first hz
  let f := fun t => (amplitude G (z t),(weights h p o (x t) (z t)).2)
  refine ⟨f,h₁.prod (((ContinuousLinearMap.snd ℝ (Fin F.ends.count → ℝ) ℝ).analyticAt _).comp h₂),
    fun t i => amplitude_apply G _ i,
    fun t => vacuum_discount h p o (x t) (z t) e.positive e.period e.long e.ends (e.read t),
    (vacuumCorrection_analytic s h p S data).comp_of_eq e.first e.left,?_,?_⟩
  · refine vacuum_fixed s h p S (x 0) (v 0) ?_ ?_
    · rw [e.left]
      exact Joint.Change.power_small θ data
    rw [e.left,Joint.Change.power_base θ data]
    rfl
  have ht := e.first.continuousAt.tendsto
  rw [e.left] at ht
  filter_upwards [ht.eventually (vacuum_split s h p S data)] with t h₃
  exact h₃ (v t)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Local
end
