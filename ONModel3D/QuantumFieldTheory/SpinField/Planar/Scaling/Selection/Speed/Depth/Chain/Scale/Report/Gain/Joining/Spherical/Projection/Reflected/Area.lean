module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Reflected.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Volume.IntegralBound
import Mathlib.MeasureTheory.Constructions.Pi

/-! In the north chart the coordinate reflection preserves Euclidean
volume and the conformal density. Hence it preserves each cover used
in the gap integral. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

namespace Reflected

open Network Network.Flow
open Mixed (Graph)
open QFTInfra.Foundation (Point radius)
open Atlas (Space Cell)
open Registration (Model)
open scoped Classical

variable {κ I : Type} {F : Frame κ} {M : Model F} {D B s : ℝ}
    {q : I → Space} {S : Finset I} {g : Graph} {w : Space} {n : ℕ}

open MeasureTheory Metric Set
open Atlas (flip reflect north chart area jac)
open Atlas.Gap (cover mass density total)

theorem volume_reflect : MeasurePreserving reflect := by
  let f (i : Fin 3) (x : ℝ) := if i = 0 then -x else x
  refine measurePreserving_pi (fun _ : Fin 3 => (volume : Measure ℝ))
    (fun _ : Fin 3 => (volume : Measure ℝ)) (f := f) ?_
  intro i
  by_cases hi : i = 0
  · simpa only [f,hi,ite_true] using Measure.measurePreserving_neg (volume : Measure ℝ)
  simp only [f,ite_eq_right hi]
  exact MeasurePreserving.id (volume : Measure ℝ)

theorem area_flip {E : Set Space} (hE : MeasurableSet E) :
    area (flip ⁻¹' E) = area E := by
  have hs : chart north ⁻¹' (flip ⁻¹' E) = reflect ⁻¹' (chart north ⁻¹' E) := by
    ext x
    have he := Atlas.Resolution.chart_mirror north x
    rw [Atlas.flip_north] at he
    rw [mem_preimage,mem_preimage,mem_preimage,mem_preimage,he]
  rw [Atlas.area_apply Atlas.north_norm (Atlas.flip_continuous.measurable hE),
    Atlas.area_apply Atlas.north_norm hE,hs]
  have h := volume_reflect.setLIntegral_comp_preimage
    ((Atlas.chart_continuous north).measurable hE) Atlas.Gap.jac_measurable
  simpa only [jac,Atlas.Resolution.unit_mirror] using h

theorem cover_flip {ι : Type} (p : ι → Space) (a : ι → ℝ) (r : ℝ) :
    cover (flip ∘ p) a r = flip ⁻¹' cover p a r := by
  ext z
  have he (i : ι) : dist (flip z) (p i) = dist z (flip (p i)) := by
    simpa only [Atlas.flip_twice] using Atlas.flip_dist z (flip (p i))
  simp only [mem_preimage,cover,mem_iUnion,mem_ofPred_eq,mem_ball,he,Function.comp_apply]

theorem gap (g : Graph) (s : ℝ) : g.mirror.gap s = g.gap s := by
  have hp : g.mirror.point = Atlas.flip ∘ g.point := funext (point g)
  have hi : g.mirror.initialScale = g.initialScale := funext (initial g)
  have he : density (Atlas.flip ∘ g.point) g.initialScale = density g.point g.initialScale := by
    funext r
    rw [density,density,Atlas.Gap.mass,Atlas.Gap.mass,measureReal_def,measureReal_def,cover_flip,
      area_flip (Atlas.Gap.cover_measurable ..)]
  rw [Graph.gap,Graph.gap,hp,hi]
  change total (Atlas.flip ∘ g.point) g.initialScale s = total g.point g.initialScale s
  rw [total,total,he]

theorem price (M : Model F) (s : ℝ) (g : Graph) :
    M.price s g.mirror = M.price s g := by
  simp only [Model.price,Model.extent,marks,gap]
  rfl

end Reflected

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
