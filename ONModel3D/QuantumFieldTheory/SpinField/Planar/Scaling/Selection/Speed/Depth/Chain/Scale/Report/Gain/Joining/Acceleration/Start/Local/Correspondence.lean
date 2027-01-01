module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Local.Parallel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Local.Direction

/-! Compute the template amplitude on the high frame and the vacuum
on the ordinary period solution. The discounted high vacuum converges to
this scalar before imposing the period equation. -/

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

theorem Repricing.period_read (e : Repricing F G c θ o q x y)
    (data : s.PeriodData) (v : ℝ → Fin R → ℝ) (hv : AnalyticAt ℝ v 0)
    (he : ∀ᶠ t in 𝓝 (0:ℝ), Joint.Change.power s θ (x t) (v t) = v t) :
    let z := lifted (θ := θ) s S x v
    ∃ f : ℝ → Values G, AnalyticAt ℝ f 0 ∧
      (∀ t i, (f t).1 i = ∑ j, z t j * G.ends.right j i) ∧
      (∀ t, HasSum (fun n : ℕ => (c⁻¹)^n * vacuumTerm G (z t)
        (value G.cost G.period_pos (G.put q θ.width (y t)) θ.width) n) (f t).2) ∧
      ∀ᶠ t in 𝓝 (0:ℝ), (f t).2 =
        Slot.pairing h.fit.one h.upper θ Flow.vacant o (x t)
          (Joint.Change.localColumn s h p S (x t) (v t)) := by
  intro z
  have hz : AnalyticAt ℝ z 0 := lifted_analytic s S e.left e.first hv
  have h₁ := ((amplitude G).analyticAt _).comp hz
  have h₂ := weights_analytic h p o e.first hz
  refine ⟨fun t => (amplitude G (z t),(weights h p o (x t) (z t)).2),
    h₁.prod (((ContinuousLinearMap.snd ℝ (Fin F.ends.count → ℝ) ℝ).analyticAt _).comp h₂),
    fun t i => amplitude_apply G _ i,?_,?_⟩
  · exact fun t => vacuum_discount h p o (x t) (z t) e.positive e.period e.long e.ends (e.read t)
  exact period_near s h p S data e.left e.first v he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Local
end
