module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Local.Unprice

/-! Two table curves are compared on their full family of word values.
Each can be relaxed to a wider graph independently of its ambient cost. -/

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

structure Repricing (F G : Frame κ) (c : ℝ) (η : Wide) (o : F.Tables) (q : G.Tables)
    (x : ℝ → Table.Map F.Tone) (y : ℝ → Table.Map G.Tone) : Prop where
  positive : 0 < c
  period : G.period = F.period
  long : G.long = F.long
  ends : G.ends = F.ends
  left : x 0 = F.slice o η.width
  right : y 0 = G.slice q η.width
  first : AnalyticAt ℝ x 0
  second : AnalyticAt ℝ y 0
  read : ∀ t, value G.cost G.period_pos (G.put q η.width (y t)) η.width =
    Calibration.High.weight c (value F.cost F.period_pos (F.put o η.width (x t)) η.width)

theorem Repricing.widen (h : Repricing F G c η o q x y)
    (hv : Steady F.cost F.period_pos o V) (hw : Steady G.cost G.period_pos q W)
    (he : η.val ≤ μ.val) :
    Repricing F G c μ o q (F.widen η.val μ.val ∘ x) (G.widen η.val μ.val ∘ y) := by
  refine ⟨h.positive,h.period,h.long,h.ends,?_,?_,
    ((F.widen _ _).analyticAt _).comp h.first,((G.widen _ _).analyticAt _).comp h.second,?_⟩
  · rw [Function.comp_apply,h.left,F.slice_widen hv η μ he]
  · rw [Function.comp_apply,h.right,G.slice_widen hw η μ he]
  intro t
  rw [Function.comp_apply,Function.comp_apply,← F.value_put hv η μ he,← G.value_put hw η μ he]
  exact h.read t

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Local
end
