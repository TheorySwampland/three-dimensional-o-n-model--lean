module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Width

/-! Attach the analytic period correction to any one validated family of signed layers. The same family is used at every larger output width. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.PeriodLayers

open Network Filter Meet Selection.Path Selection.Path.Series
open Move Secant
open Network.Flow (Wide)
open scoped Topology

variable {ι κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ] [Nonempty κ]
    [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {F : Flow.Frame κ} {r : ℕ} {N : Flow.Tuning κ} {o : F.Tables} {V : Flow.Family → ℝ}
    {B : F.Solvable ι N r o V} {α u η γ : Wide} {τ θ : ℝ}
    {Z : Table.Map F.Tone → Layers F.Tone r}

/-- The uncorrected field and the signed insertion acquire the same loss of width. -/
def moving (_h : PeriodLayers B α u τ Z) (θ : ℝ) (γ : Wide) (v : Table.Map F.Tone) :
    (Fin r → ℝ) →L[ℝ] Table.Map F.Tone :=
  let x := F.widen α.val u.val v
  total_field θ (F.widen u.val γ.val) (phaseEntry F.Tone r τ)
    (Z v) ((B.equationAt u).period x) (B.flow u.val γ.val x)

variable (h : PeriodLayers B α u τ Z)

theorem moving_analytic (data : B.PeriodData) (hv : u.val < γ.val) (ht : θ ∈ Set.Ioo τ 1) :
    AnalyticAt ℝ (h.moving θ γ) (F.slice o α.width) := by
  have he := F.slice_widen B.steady α u h.room.le
  have hp := (F.widen α.val u.val).analyticAt (F.slice o α.width)
  exact (h.physical_rows data hv ht.1 ht.2).analytic_full
    ((B.equationAt u).period_analytic.comp_of_eq hp he)
    ((congrArg (B.equationAt u).period he).trans (data.period_zero u))
    ((Flow.Joint.Arc.flow_analytic B (η := u) (β := γ) hv).comp_of_eq hp he)

set_option maxHeartbeats 1000000 in
theorem moving_width (hu : u.val < η.val) (hη : η.val ≤ γ.val) (x : Table.Map F.Tone) :
    (F.widen η.val γ.val).comp (h.moving θ η x) = h.moving θ γ x := by
  have he (y : Table.Map F.Tone) :
      F.widen η.val γ.val (F.widen u.val η.val y) = F.widen u.val γ.val y :=
    DFunLike.congr_fun (Table.relax_comp F.size F.size_nonneg F.measurable_tone hu.le hη) y
  have hf := Lag.flow_width B hu hη (F.widen α.val u.val x)
  apply ContinuousLinearMap.ext
  intro y
  simp only [moving,total_field,ContinuousLinearMap.comp_apply,_root_.add_apply,map_add,he]
  exact congrArg (· + _) (DFunLike.congr_fun hf y)

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {l : Filter ℕ} {w : ℕ → ℝ} {q : Family ℕ X (Table.Map F.Tone)}
    {R : Family ℕ X (X →L[ℝ] (Fin r → ℝ))}
    {a t : FormalMultilinearSeries ℝ (Table.Map F.Tone) ((Fin r → ℝ) →L[ℝ] Table.Map F.Tone)}

set_option maxHeartbeats 1500000 in
theorem moving_close (hu : u.val < η.val) (hη : η.val ≤ γ.val)
    (hw : PositiveScale l w) (hq : BoundedCoeff l q)
    (ho : Tendsto (fun s => origin (q s)) l (𝓝 (F.slice o α.width)))
    (hR : BoundedCoeff l R)
    (h₁ : HasFPowerSeriesAt (h.moving θ η) a (F.slice o α.width))
    (h₂ : HasFPowerSeriesAt (h.moving θ γ) t (F.slice o α.width)) :
    Close l w (fixed X (F.widen η.val γ.val) ⋄ atTable a (F.slice o α.width) q ⋄ R)
      (atTable t (F.slice o α.width) q ⋄ R) := by
  have hf := (Evaluates.constant (F.widen η.val γ.val)).compose
    (Evaluates.field h₁ hq ho hw.zero) hw.zero
  have hc := hf.close (Evaluates.field h₂ hq ho hw.zero) hq ho hw
    (.of_forall (h.moving_width hu hη))
  exact (chain_assoc _ _ _).symm.trans (hc.left _ hR)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.PeriodLayers
end
