module

public import ONModel3D.StatisticalMechanics.Cylinder.Band.Site
import Mathlib.Tactic

/-! The row pairing for two copies of one finite time table. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Band

open MeasureTheory Finset
open Periodic (T law)

variable {N L : ℕ+} {n : ℕ} {I : Type} [Fintype I]

def table (i : Fin N) (w : I → ℝ) (t : I → ZMod n) (y : ZMod L.val) (s : Row N L n) : ℝ :=
  ∑ j, w j * (s (t j,y)).val i

theorem continuous_table (i : Fin N) (w : I → ℝ) (t : I → ZMod n) (y : ZMod L.val) :
    Continuous (table (L := L) i w t y) := by
  unfold table
  fun_prop

variable [NeZero n]

theorem cross_table (β : ℝ) (i : Fin N) (w : I → ℝ) (t : I → ZMod n)
    (x y z : ZMod L.val) :
    cross β (table (L := L) i w t y) (table i w t z) x =
      ∑ j, ∑ k, w j * w k * site (L := L) β i (t k - t j,x,z-y) := by
  let μ := law N L β n
  let H (j k : I) (σ : T n L → Spin N) :=
    w j * w k * ((σ (t j,0,y)).val i * (σ (t k,x,z)).val i)
  have hi (j k : I) : Integrable (H j k) μ :=
    (continuous_const.mul ((continuous_site i _).mul
      (continuous_site i _))).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have he (σ : T n L → Spin N) :
      table i w t y (row 0 σ) * table i w t z (row x σ) = ∑ j, ∑ k, H j k σ := by
    rw [table,table,sum_mul]
    refine sum_congr rfl fun j _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun k _ => ?_
    simp only [H,row]
    ring
  unfold cross
  simp_rw [he]
  rw [integral_finsetSum _ (fun j _ => integrable_finsetSum _ (fun k _ => hi j k))]
  refine sum_congr rfl fun j _ => ?_
  rw [integral_finsetSum _ (fun k _ => hi j k)]
  refine sum_congr rfl fun k _ => ?_
  unfold H
  rw [integral_const_mul,site_shift]
  simp

theorem table_shift (β : ℝ) (i : Fin N) (w : I → ℝ) (t : I → ZMod n)
    (x y : ZMod L.val) :
    cross β (table (L := L) i w t y) (table i w t y) x =
      cross β (table (L := L) i w t 0) (table i w t 0) x := by
  simp only [cross_table,sub_self]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Band
end
