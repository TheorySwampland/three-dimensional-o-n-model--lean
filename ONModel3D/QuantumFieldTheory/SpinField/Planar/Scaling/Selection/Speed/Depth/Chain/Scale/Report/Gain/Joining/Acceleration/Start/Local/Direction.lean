module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Local.Period

/-! The period equation supplies the analytic change of coordinates for the
arm coefficients. The fixed-direction condition is needed only when
identifying the vacuum with the full period column. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Local

open Network Network.Flow MeasureTheory
open Letter.Period.Magnetic (N)
open Support (Fiber)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u r U T b : ℝ} {X : Finset Site}

open Network.Flow.Slot (Mass)
open Filter
open scoped Topology NNReal

variable {τ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Fintype τ] [MeasurableSpace τ] [DiscreteMeasurableSpace τ]
    {θ : Wide} {R : ℕ} {o : F.Tables} {V : Flow.Family → ℝ} {P : Tuning κ}
    (s : F.Solvable τ P R o V) (h : Slot.Room F u θ (F.ratio.val^3))
    (p : Slot.Placement F u) (S : (τ → ℝ) →L[ℝ] κ → ℝ)

variable {x : ℝ → Table.Map F.Tone} {v : ℝ → Fin R → ℝ}

def lifted (x : ℝ → Table.Map F.Tone) (v : ℝ → Fin R → ℝ) (t : ℝ) :=
  Joint.Change.lift s θ S (x t) (v t)

theorem lifted_analytic (h₀ : x 0 = F.slice o θ.width)
    (hx : AnalyticAt ℝ x 0) (hv : AnalyticAt ℝ v 0) :
    AnalyticAt ℝ (lifted (θ := θ) s S x v) 0 :=
  Flow.analytic_apply ((Joint.Change.lift_analytic s θ S).comp_of_eq hx h₀) hv

theorem period_near (d : s.PeriodData) (h₀ : x 0 = F.slice o θ.width)
    (hx : AnalyticAt ℝ x 0) (v : ℝ → Fin R → ℝ)
    (hv : ∀ᶠ t in 𝓝 (0:ℝ), Joint.Change.power s θ (x t) (v t) = v t) :
    ∀ᶠ t in 𝓝 (0:ℝ), (weights h p o (x t) (lifted (θ := θ) s S x v t)).2 =
      Slot.pairing h.fit.one h.upper θ Flow.vacant o (x t)
        (Joint.Change.localColumn s h p S (x t) (v t)) := by
  have ha := ((Joint.Change.power_analytic θ d).comp_of_eq hx h₀).continuousAt
  have ht := ha.tendsto.norm.const_mul |(1/2:ℝ)|
  have hb : |(1/2:ℝ)| * ‖(Joint.Change.power s θ ∘ x) 0‖ < 1 := by
    rw [Function.comp_apply,h₀]
    exact Joint.Change.power_small θ d
  filter_upwards [ht.eventually (gt_mem_nhds hb),hv] with t h₁ h₂
  exact vacuum_fixed s h p S (x t) (v t) h₁ h₂

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Local
end
