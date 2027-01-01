module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Local.Split

/-! Near the reference sheet the missing period contribution is a
single analytic operator on the residual of the period equation.
The operator is defined before the direction is chosen. -/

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
open scoped Topology

variable {τ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Fintype τ] [MeasurableSpace τ] [DiscreteMeasurableSpace τ]
    {θ : Wide} {R : ℕ} {o : F.Tables} {V : Flow.Family → ℝ} {P : Tuning κ}
    (s : F.Solvable τ P R o V) (h : Slot.Room F u θ (F.ratio.val^3))
    (p : Slot.Placement F u) (S : (τ → ℝ) →L[ℝ] κ → ℝ)

set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

def columnCorrection (x : Table.Map F.Tone) : (Fin R → ℝ) →L[ℝ] Mass F u :=
  correction h ((p.column θ).comp (Joint.Change.lift s θ S x)) (Joint.Change.power s θ x)

theorem columnCorrection_analytic (d : s.PeriodData) :
    AnalyticAt ℝ (columnCorrection s h p S) (F.slice o θ.width) :=
  correction_analytic h
    (Chart.analytic_comp (analyticAt_const (v := p.column θ)) (Joint.Change.lift_analytic s θ S))
    (Joint.Change.power_analytic θ d) (Joint.Change.power_small θ d)

theorem column_split (d : s.PeriodData) :
    ∀ᶠ x in 𝓝 (F.slice o θ.width), ∀ v : Fin R → ℝ,
      Joint.Change.localColumn s h p S x v =
        unitArms h (p.column θ (Joint.Change.lift s θ S x v)) +
        columnCorrection s h p S x (Joint.Change.power s θ x v - v) := by
  have ht := (Joint.Change.power_analytic θ d).continuousAt.tendsto.norm.const_mul |(1/2:ℝ)|
  filter_upwards [ht.eventually (gt_mem_nhds (Joint.Change.power_small θ d))] with x hx v
  exact arm_split h ((p.column θ).comp (Joint.Change.lift s θ S x))
    (L := Joint.Change.power s θ x) hx v

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Local
end
