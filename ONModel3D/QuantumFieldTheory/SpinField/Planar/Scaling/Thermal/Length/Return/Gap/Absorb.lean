module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Gap.Sign
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Descent.Surface
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Gap.Retain
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Gap.Deficit
import MaximalCorrelation.Covariance

/-! Use the stable two-sign table and the signed torus comparison to
absorb the mixed marks. The nonnegativity statement allows all four
windows to overlap, and the squared estimate allows signed base doses. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Gap

open Collision
open Collision.Gap (edge deficit gain edge_comm diagonal deficit_blend deficit_comm_left absorb)
open Collision.Ring (spinUnit spinUnit_pos)
open Replica.Free (Dose)
open QFTInfra.LatticeMaximalCorrelation (sq_le_of_quadratic)

variable {ν : State} {X U V Y : Dose} {t : ℝ}

theorem edge_nonneg (hν : Active ν) (z : UnitFn) (n : ℕ)
    (hx : 0 ≤ X) (hy : 0 ≤ Y) : 0 ≤ edge ν z n X Y :=
  (hν.side_result z n hx hy hy hx).nonneg [true] [true]

theorem deficit_nonneg (hν : Active ν) (z : UnitFn) (n : ℕ)
    (hx : 0 ≤ X) (hu : 0 ≤ U) (hv : 0 ≤ V) (hy : 0 ≤ Y) :
    0 ≤ deficit ν z n X U V Y := by
  have h := (hν.side_result z n hx hy hv hu).remove true [false] [true,false]
  rw [Removal.mark_cons, Removal.mark_cons] at h
  simp only [Removal.mark, List.length_nil, Finset.univ_eq_empty, Finset.sum_empty, add_zero] at h
  exact sub_nonneg.mpr h

theorem deficit_le (hν : Active ν) (z : UnitFn) (n : ℕ)
    (hx : 0 ≤ X) (hv : 0 ≤ V) (hy : 0 ≤ Y) :
    deficit ν z n X X V Y ≤ 2 * edge ν z n X V * edge ν z n X Y := by
  have h := (hν.side_result z n hx hy hv hx).nonneg [true,true] [true,false]
  rw [deficit]
  refine (sub_le_self _ h).trans_eq ?_
  ring

theorem deficit_self_nonneg (hν : Active ν) (z : UnitFn) (n : ℕ)
    (X : Dose) (hv : 0 ≤ V) (hy : 0 ≤ Y) : 0 ≤ deficit ν z n X X V Y := by
  rw [diagonal]
  exact mul_nonneg (mul_nonneg zero_le_two (pow_nonneg (spinUnit_pos z n).le _))
    (hν.deficit_nonneg X hv hy)

theorem deficit_sq (hν : Active ν) (z : UnitFn) (n : ℕ)
    (X U : Dose) (hv : 0 ≤ V) (hy : 0 ≤ Y) :
    deficit ν z n X U V Y ^ 2 ≤ deficit ν z n X X V Y * deficit ν z n U U V Y := by
  apply sq_le_of_quadratic
  intro t
  have h := deficit_self_nonneg hν z n (t • X + U) hv hy
  rw [deficit_blend, deficit_comm_left ν z n X (t • X + U),
    deficit_comm_left ν z n U (t • X + U), deficit_blend, deficit_blend,
    deficit_comm_left ν z n U X] at h
  exact h.trans_eq (by ring)

theorem retain (hν : Active ν) (z : UnitFn) (n : ℕ)
    {X V Y W : Dose} (hx : 0 ≤ X) (hv : 0 ≤ V) (hy : 0 ≤ Y) (hw : 0 ≤ W)
    (ht : 0 < t) :
    t * deficit ν z n X X V W * edge ν z n Y W ≤
      t * gain ν z n X V Y W + deficit ν z n X X V Y * edge ν z n V W +
      2 * t^2 * edge ν z n X W ^ 2 * edge ν z n Y W := by
  have hd := deficit_nonneg hν z n hx hx hv hy
  have hZ := (deficit_sq hν z n X W hv hy).trans (mul_le_mul_of_nonneg_left
    (deficit_le hν z n hw hv hy) hd)
  rw [edge_comm ν z n W V,edge_comm ν z n W Y,mul_assoc 2] at hZ
  have hV := edge_nonneg hν z n hv hw
  have hY := edge_nonneg hν z n hy hw
  have h' := absorb (t := t) (c := edge ν z n X W) hd hV hY (by
    simpa only [mul_assoc] using hZ)
  rw [gain,edge_comm ν z n W V,edge_comm ν z n W Y]
  linarith only [h',mul_nonneg ht.le (mul_nonneg (deficit_nonneg hν z n hx hx hy hw) hV)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Gap
