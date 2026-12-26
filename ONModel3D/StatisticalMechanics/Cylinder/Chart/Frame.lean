module

public import ONModel3D.StatisticalMechanics.Cylinder.Chart.Projection
public import ONModel3D.StatisticalMechanics.Cylinder.Rotor.Product
import Mathlib.Tactic

/-! Coordinates of the ordered rotation at unit width. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Chart

open MeasureTheory Set Filter Rotor
open scoped Pointwise ENNReal Topology

variable {N L : ℕ+}

open Direction

def point (L : ℕ+) (a : Field N) : Spin N := column (turn L a)

theorem continuous_point (N L : ℕ+) : Continuous (point (N := N) L) :=
  continuous_column.comp (continuous_turn N L)

def frame (l : List (Axis N)) (i : Fin N) (a : Field N) : ℝ :=
  (representative 1 l a).val i 0

theorem frame_apply (a : Field N) (i : Fin N) :
    (point 1 a).val i = frame (order N) i a := column_apply _ _

theorem frame_zero (l : List (Axis N)) (i : Fin N) :
    frame l i 0 = if i = 0 then 1 else 0 := by
  have h : representative 1 l 0 = 1 := by
    induction l with
    | nil => rfl
    | cons j l ih => simp [representative_cons, ih, Casimir.rot_zero]
  rw [frame, h]
  exact Matrix.one_apply

theorem point_zero (N : ℕ+) : point 1 (0 : Field N) = north N := by
  apply Subtype.ext
  exact PiLp.ext fun i => by rw [frame_apply, frame_zero, north_apply]

theorem frame_cons (j : Axis N) (l : List (Axis N)) (i : Fin N) (a : Field N) :
    frame (j :: l) i a = (plane 0 j (a j)).mulVec (fun k => frame l k a) i := by
  simp only [frame, representative_cons]
  change (plane (N := N) 0 j.val (a j / Real.sqrt (1:ℕ+).val) * (representative 1 l a).val) i 0 = _
  simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]

theorem frame_skip (j : Axis N) (l : List (Axis N)) {i : Axis N} (hi : i ≠ j) (a : Field N) :
    frame (j :: l) i a = frame l i a := by
  rw [frame_cons, Casimir.plane_other i.property.ne' (show i.val ≠ j.val from
    fun h => hi (Subtype.ext h))]

theorem frame_absent (l : List (Axis N)) {i : Axis N} (hi : i ∉ l) (a : Field N) :
    frame l i a = 0 := by
  induction l with
  | nil =>
    change (1 : Matrix (Fin N) (Fin N) ℝ) i 0 = 0
    simp [i.property.ne']
  | cons j l ih =>
    simp only [List.mem_cons, not_or] at hi
    rw [frame_skip _ _ hi.1, ih hi.2]

theorem frame_entry (j : Axis N) (l : List (Axis N)) (hj : j ∉ l) (a : Field N) :
    frame (j :: l) j a = Real.sin (a j) * frame l 0 a := by
  rw [frame_cons, Casimir.plane_second j.property.ne, frame_absent l hj, mul_zero, add_zero]

theorem smooth_frame (l : List (Axis N)) (i : Fin N) : ContDiff ℝ 1 (frame l i) := by
  induction l generalizing i with
  | nil => exact contDiff_const
  | cons j l ih =>
    simp only [funext (frame_cons j l i)]
    by_cases h : i = 0
    · subst i
      simp only [Casimir.plane_first j.property.ne]
      exact (((contDiff_apply ℝ (fun _ : Axis N => ℝ) j).cos).mul (ih 0)).sub
        (((contDiff_apply ℝ (fun _ : Axis N => ℝ) j).sin).mul (ih j))
    by_cases hk : i = j.val
    · subst i
      simp only [Casimir.plane_second j.property.ne]
      exact (((contDiff_apply ℝ (fun _ : Axis N => ℝ) j).sin).mul (ih 0)).add
        (((contDiff_apply ℝ (fun _ : Axis N => ℝ) j).cos).mul (ih j))
    simp only [Casimir.plane_other h hk]
    exact ih i

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Chart
end
