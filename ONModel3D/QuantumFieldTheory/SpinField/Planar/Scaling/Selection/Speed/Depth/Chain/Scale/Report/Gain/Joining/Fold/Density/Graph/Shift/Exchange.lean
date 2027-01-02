module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Shift.Affine
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Move.Substitution

/-! Substitute the whole displaced ordinary chart into an analytic formula. A static identity on a neighborhood of the original chart determines the transported result modulo the measured drift. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Shift

open Filter Asymptotics Meet Network Selection.Path Selection.Path.Series
open Move Secant
open Network.Flow (Frame Wide)
open scoped Topology
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 1024
set_option maxRecDepth 5400


variable {κ : Type} {F : Frame κ} (o : F.Tables) (u : Wide) {ρ : ℝ}

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {l : Filter ℕ} {w : ℕ → ℝ} {v : Family ℕ X X}
    {p : Family ℕ X (Table.Map F.Tone)}

variable (hρ : ρ ∈ Set.Ioo (0:ℝ) 1)
    {A : Family ℕ X (Table.Map Row)}

theorem chart_analytic (z : Table.Map F.Tone) :
    AnalyticAt ℝ (fun x => ordinary u hρ (F.put o u.width x)) z := by
  simp only [stationary]
  exact analyticAt_const.add (((weigh (measurable_stamp F) hρ).comp (slope F u)).analyticAt _)

theorem exchange {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {H : Table.Map Row → Y} {K : Table.Map F.Tone → Y}
    {a : FormalMultilinearSeries ℝ (Table.Map Row) Y}
    {b : FormalMultilinearSeries ℝ (Table.Map F.Tone) Y}
    (hw : PositiveScale l w) (hv : (fun s => origin (v s)) =O[l] w)
    (hp : BoundedCoeff l p) (ho : Tendsto (fun s => origin (p s)) l (𝓝 (F.slice o u.width)))
    (hA : BoundedCoeff l A) (hm : Modulo l w v A (reference o u hρ p))
    (hH : HasFPowerSeriesAt H a (ordinary u hρ o))
    (hK : HasFPowerSeriesAt K b (F.slice o u.width))
    (he : ∀ᶠ z in 𝓝 (F.slice o u.width), H (ordinary u hρ (F.put o u.width z)) = K z) :
    BoundedCoeff l (atTable a (ordinary u hρ o) A) ∧
    Modulo l w v (atTable a (ordinary u hρ o) A) (atTable b (F.slice o u.width) p) := by
  have hc := (chart_analytic o u hρ (F.slice o u.width)).continuousAt
  have hr := reference_eval (w := w) o u hρ hp
  have hl := hr.limit ho hw.zero hc
  rw [F.put_slice] at hl
  have ha : Tendsto (fun s => origin (A s)) l (𝓝 (ordinary u hρ o)) := by
    have hg := (hm.origin_limit (hw.pos.mono fun _ h => h.le) hw.zero
      (hv.trans_tendsto hw.zero)).add hl
    simpa only [sub_add_cancel,zero_add] using! hg
  have h₁ := substitute_modulo hH hA hr.bounded hl hw hv hm
  have h₂ := hr.bind (Evaluates.field hH hr.bounded hl hw.zero) hp ho hw.zero hc
    (by simpa only [F.put_slice] using hH.analyticAt)
  exact ⟨(Evaluates.field hH hA ha hw.zero).bounded,
    h₁.trans ((h₂.close (Evaluates.field hK hp ho hw.zero) hp ho hw he).modulo v)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Shift
end
