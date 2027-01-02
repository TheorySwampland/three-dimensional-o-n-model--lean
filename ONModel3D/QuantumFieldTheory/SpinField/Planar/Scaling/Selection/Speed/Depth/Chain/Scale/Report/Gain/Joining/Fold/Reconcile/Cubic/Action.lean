module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey.Experiment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Omit.Action
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Window

/-! Transport each marked site, preserving its reference distance and associating
a sign with its original color. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Cubic

open Survey (Index)
open Recovery.Letter.Restart.Symmetry (Group3 Space site point_linear point_linear_apply embed_site)
open Stress.Fixed.Construction.Mesh.Height (embed_norm)

def turnMark (a : Group3) (u : Signal.Mark) : Signal.Mark :=
  (site a.1 u.1,u.2.1,a.2.perm u.2.2)

def sign (a : Group3) (w : List Signal.Mark) : ℝ :=
  ∏ i : Index w, a.2.sign (w.get i).2.2

theorem site_norm (v : Space) (x : Site) : ‖site v x‖ = ‖x‖ := by
  rw [← embed_norm,embed_site,← point_linear_apply,LinearIsometryEquiv.norm_map,embed_norm]

structure Matching (a : Group3) (w w' : List Signal.Mark) where
  order : Index w ≃ Index w'
  place : ∀ i, w'.get (order i) = turnMark a (w.get i)

namespace Matching

variable {a : Group3} {w w' : List Signal.Mark} (p : Matching a w w')

def mapped (a : Group3) (w : List Signal.Mark) : Matching a w (w.map (turnMark a)) where
  order := finCongr (by rw [List.length_map])
  place i := by simp [List.get_eq_getElem]

end Matching

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Cubic
end
