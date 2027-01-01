module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Magnetic.Mirror
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Column.Flip
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Registration.Model

/-! The mirror keeps the native scales, lengths, slot indices and the
number of marked items. The physical points are reflected in the sphere. -/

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

theorem radius_reflect (x : Point 2) : QFTInfra.Foundation.radius (Atlas.reflect x) = QFTInfra.Foundation.radius x := by
  rw [← sq_eq_sq₀ (show 0 ≤ QFTInfra.Foundation.radius _ from Real.sqrt_nonneg _)
    (show 0 ≤ QFTInfra.Foundation.radius _ from Real.sqrt_nonneg _),Atlas.radius_sq,Atlas.radius_sq]
  simp [Atlas.reflect]

theorem point (g : Graph) (i : Fin g.word.1) :
    g.mirror.point i = Atlas.flip (g.point i) := by
  change Atlas.chart (Atlas.flip (g.pole i)) (Graph.mirrorItem (g.word.2 i)).center = _
  rw [Graph.mirror_center]
  exact Atlas.Resolution.chart_mirror _ _

theorem initial (g : Graph) (i : Fin g.word.1) :
    g.mirror.initialScale i = g.initialScale i := by
  simp only [Graph.initialScale,Graph.mirror,Function.comp_apply,Graph.mirror_center,
    Graph.mirror_first,Atlas.Resolution.unit_mirror]

theorem final (g : Graph) (B : ℝ) (i : Fin g.word.1) :
    g.mirror.finalScale B i = g.finalScale B i := by
  simp only [Graph.finalScale,Graph.mirror,Function.comp_apply,Graph.mirror_center,
    Graph.mirror_last,Atlas.Resolution.unit_mirror]

theorem hole (g : Graph) (D : ℝ) (i : Fin g.word.1) :
    g.mirror.holeScale D i = g.holeScale D i := by
  have hh (x : Item) : (Graph.mirrorItem x).hole D = x.hole D := by
    cases x <;> rfl
  simp only [Graph.holeScale,Graph.mirror,Function.comp_apply,Graph.mirror_center,
    hh,Atlas.Resolution.unit_mirror]

theorem marks (g : Graph) : count g.mirror.word.2 = count g.word.2 :=
  Finset.sum_congr rfl fun i _ => Graph.mirror_marks (g.word.2 i)

theorem tuned (h : F.Tuned g.word) : F.Tuned g.mirror.word := by
  intro i
  change F.period ^ F.octave (Graph.mirrorItem (g.word.2 i)).first =
    (Graph.mirrorItem (g.word.2 i)).first
  rw [Graph.mirror_first]
  exact h i

end Reflected

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
