module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Available
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Arc.Slice

/-! Use one analytic table to represent the marked germ and its
ordinary counterpart. Relax it to the larger width only after the
weak table has been selected. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed

open Filter Network Network.Flow
open Letter.Period
open Magnetic.Germ (sample)
open Magnetic.Print (scaled)
open Speed.Depth.Radial.Magnetic.Word.Profile (reduce)
open MvPowerSeries

namespace Bare.Rooted

variable {κ : Type} {F : Frame κ} {o : F.Tables} {a : Grade.Gain F o}
    {r M : ℕ} {Z I : Fin r → MvPowerSeries (Fin r) ℝ}
    {Y : Flow.Family → MvPowerSeries (Fin r) ℝ} {μ θ : Wide}
    {x : (Fin r → ℝ) → Table.Map F.Tone}

set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 4096

structure ChartPrint (a : Grade.Gain F o) (Z : Fin r → MvPowerSeries (Fin r) ℝ)
    (Y : Flow.Family → MvPowerSeries (Fin r) ℝ) (M : ℕ) (μ : Wide)
    (x : (Fin r → ℝ) → Table.Map F.Tone) : Prop where
  analytic : AnalyticAt ℝ x 0
  base : x 0 = F.slice a.sheet μ.width
  graded : ∀ i, sample Z M (fun z => x z i) =
    Speed.Depth.Radial.Magnetic.Word.Profile.reduce Z M (scaled F (a.raised Y) μ.val i)
  ordinary : ∀ i, sample Z M (fun z => a.down (x z) i) =
    Speed.Depth.Radial.Magnetic.Word.Profile.reduce Z M (scaled F Y μ.val i)

theorem chart_print (ha : AnalyticAt ℝ x 0) (hb : x 0 = F.slice a.sheet μ.width)
    (hs : ∀ i, sample Z M (fun z => x z i) =
      Speed.Depth.Radial.Magnetic.Word.Profile.reduce Z M (scaled F (a.raised Y) μ.val i)) :
    ChartPrint a Z Y M μ x :=
  ⟨ha,hb,hs,a.down_sample (η := μ) ha hs⟩

theorem ChartPrint.widen (h : ChartPrint a Z Y M μ x) {V : Flow.Family → ℝ}
    (hv : Steady F.cost F.period_pos o V) (hw : μ.val ≤ θ.val) :
    ChartPrint a Z Y M θ (F.widen μ.val θ.val ∘ x) := by
  refine chart_print (((F.widen _ _).analyticAt _).comp h.analytic) ?_
    (Joint.Arc.larger h.analytic hw h.graded)
  rw [Function.comp_apply,h.base,F.slice_widen (a.steady hv) μ θ hw]

end Bare.Rooted

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed
end
