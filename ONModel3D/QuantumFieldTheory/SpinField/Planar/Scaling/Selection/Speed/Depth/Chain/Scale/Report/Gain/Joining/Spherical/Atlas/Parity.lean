module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Face
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp

/-! The transition between mirrored frames is the same reflection
of Euclidean coordinates on all eight facets. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas

open QFTInfra.Foundation (Point radius)
open WithLp Matrix
open scoped RealInnerProductSpace ContDiff Topology Classical


def reflect (x : Point 2) : Point 2 := fun i => if i = 0 then -x i else x i

theorem flip_sub (p q : Space) : flip (p-q) = flip p - flip q := by
  ext i
  simp only [flip,PiLp.sub_apply,ofLp_toLp]
  split <;> ring

theorem flip_neg (p : Space) : flip (-p) = -flip p := by
  ext i
  by_cases hi : i = 0 <;> simp [flip,hi]

theorem flip_north : flip north = north := by
  ext i
  fin_cases i <;> simp [flip,north]

theorem flip_inner (p q : Space) : ⟪flip p,flip q⟫ = ⟪p,q⟫ := by
  simp [PiLp.inner_apply,Fin.sum_univ_four,flip]

theorem flip_swing (z p : Space) : swing (flip z) (flip p) = flip (swing z p) := by
  have he : north-flip z = flip (north-z) := by rw [flip_sub,flip_north]
  simp only [swing,Submodule.reflection_orthogonal_apply,Submodule.reflection_singleton_apply]
  have hd (v : Space) : flip ((2:ℕ) • v) = (2:ℕ) • flip v := by
    rw [two_smul,two_smul,← sub_neg_eq_add,flip_sub,flip_neg,sub_neg_eq_add]
  conv_rhs => rw [flip_neg,flip_sub,hd,flip_smul]
  rw [he,flip_norm,flip_inner]

theorem flip_coord (z p : Space) : coord (flip z) (flip p) = reflect (coord z p) := by
  funext i
  simp only [coord,reflect,flip_swing]
  fin_cases i <;> simp [flip]; ring

theorem Cell.normal_mirror {n : ℕ} (u : Cell n) :
    u.mirror.face.normal = flip u.face.normal := by
  ext i
  by_cases h : i = u.1
  · subst i
    by_cases he : u.1 = 0 <;> cases hb : u.2.1 <;>
      simp [Face.normal,face,mirror,flip,EuclideanSpace.single,PiLp.single_apply,hb,he]
  simp [Face.normal,face,mirror,flip,EuclideanSpace.single,PiLp.single_apply,h]

theorem Cell.coord_mirror {n : ℕ} (u : Cell n) :
    coord u.mirror.face.normal u.mirror.center = reflect (coord u.face.normal u.center) := by
  rw [normal_mirror,center_mirror,flip_coord]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas
end
