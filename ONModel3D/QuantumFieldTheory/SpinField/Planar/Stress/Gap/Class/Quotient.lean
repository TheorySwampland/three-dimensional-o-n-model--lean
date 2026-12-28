module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Class.Character
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Pair.Geometry

/-!
# A cubic lattice insertion in the separated quotient

The section of the quotient can change a representative at each lattice
spacing. Its plane limits, including the limits for the reflected
polarizations, determine the image of the original insertion.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower

open Critical Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.Lattice.MaximalCorrelation (axisReflection)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}
    {n : ℕ → ℕ} {E : Type} [AddCommGroup E] [Module ℝ E] {P : System ν z n E}
    {c : Part} {Z : Local c n} {x : E} {u p : ℝ}

namespace Readings

variable (R : Readings P)

include R in
theorem project_reads (p : ℝ) (x : E) :
    Class.Reads (P.quotient.model p) (P.source x).X (P.project x) := by
  intro y
  have he := P.project_plane R.twist R.growing one_pos x (y : P.carrier)
  rw [P.project_val] at he
  rw [he]
  simpa only [show (2 : ℝ) * (1/2) = 1 by norm_num] using!
    P.plane_mirror (by norm_num : (0 : ℝ) < 1/2) x (y : P.carrier)

include R in
theorem project_motion (S : Symmetry P) (p : ℝ) (g : Motion) (x : E) :
    Class.Reads (P.quotient.model p) (fun k σ => (P.source x).X k (σ ∘ g.index))
      (S.rotate g (P.project x)) := by
  change Class.Reads _ (g.act (P.source x).X) _
  rw [S.rotate_project, ← S.value]
  exact R.project_reads p _

include R in
theorem project_image (S : Symmetry P) (p : ℝ) (hx : (P.source x).X = Z.X) :
    Class.Image (P.quotient.model p) S.J Z (P.project x) := by
  constructor
  · rw [← hx]
    exact R.project_reads p x
  · intro i
    have he := R.project_motion S p (Motion.coord i) x
    rw [hx, Motion.coord_index] at he
    rw [Symmetry.J, planeMotion_basis]
    exact he
  · have he := R.project_motion S p Motion.face x
    rw [hx, Motion.face_index] at he
    rw [Symmetry.J, planeMotion_face]
    exact he

include R in
theorem project_pair (hx : (P.source x).X = Z.X) (hu : 0 < u) :
    Tendsto (fun k => mixed ν (Z.X k) (Z.X k) 0 (twice ⌊u * n k⌋₊)) atTop
      (𝓝 (P.quotient.plane (2*u) (P.project x) (P.project x))) := by
  have he : (reflected (P.source x)).X = Z.X := by
    funext j σ
    change (P.source x).X j (σ ∘ axisReflection 2 0) = _
    rw [hx]
    cases c with
    | diagonal => exact (Z.admissible j).diagonal_axis σ 2
    | shear => exact (Z.admissible j).shear_axis_two σ
  rw [P.project_plane R.twist R.growing (by positivity)]
  have hl := P.plane_mirror hu x x
  rwa [hx, he] at hl

theorem project_upper (hx : (P.source x).X = Z.X) (hd : Z.Degree p) :
    P.project x ∈ P.quotient.space p :=
  P.project_degree.mpr ((PointSource.degree_congr (V := Z.source) hx).mpr hd.source)

end Readings

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower
end
