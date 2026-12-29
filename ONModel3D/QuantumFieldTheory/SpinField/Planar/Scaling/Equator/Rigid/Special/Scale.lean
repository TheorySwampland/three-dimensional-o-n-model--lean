module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Site
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Potential
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Change the spacing of the prescribed magnetic velocity while
keeping the marked sites fixed. Both the central derivative and
the discrete strain are unchanged by this calibration. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special

open Critical NonGaussian QFTInfra.Foundation
open Selection Selection.Observation Selection.Observation.Estimate
open Selection.Observation.Estimate.Ward
open Selection.Observation.Estimate.Discrete.Cover
open Stress.Fixed.Construction
open Trace.Motion (special)
open UniqueCFT (wardVector sqLength)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticePoint)

variable {ν : Mesh.Grid.Law} {a b : Spacing} {n m : ℕ} {u h : ℝ}

def direction (a : Spacing) (x : Fin n → Site) : Fin n → Point 2 :=
  fun j => special.field (latticePoint a.val (x j))

def rescale (a b : Spacing) (v : Fin n → Point 2) : Fin n → Point 2 :=
  fun j => (b.val / a.val) • v j

theorem scaled (a b : Spacing) (H : ℕ) (x : Fin n → Site) (v : Fin n → Point 2) :
    Stream.Scaled a b (tensor H x v) (tensor H x (rescale a b v)) := by
  have ha : 0 < a.val := a.property
  intro i j y
  simp only [tensor,atom,Finset.mul_sum,rescale,Pi.smul_apply,smul_eq_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  field_simp

theorem work_rescale (ν : Mesh.Grid.Law) (a b : Spacing)
    (l : Fin n → Fin 2) (x : Fin n → Site) (v : Fin n → Point 2) :
    work ν b l x (rescale a b v) = work ν a l x v := by
  have ha : 0 < a.val := a.property
  have hb : 0 < b.val := b.property
  unfold work
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [rescale,Pi.smul_apply,smul_eq_mul]
  field_simp

theorem work_direction (ν : Mesh.Grid.Law) (a : Spacing)
    (l : Fin n → Fin 2) (x : Fin n → Site) :
    work ν a l x (direction a x) = velocity ν a l x := rfl

theorem field_bound (x : Point 2) : ‖special.field x‖ ≤ 5 * ‖x‖^2 := by
  have hlen : ‖sqLength x‖ ≤ 3 * ‖x‖^2 := by
    change ‖∑ i : Fin 3, x i * x i‖ ≤ _
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ => ‖x‖^2)
      fun i _ => ?_).trans_eq ?_)
    · rw [norm_mul,sq]
      exact mul_self_le_mul_self (norm_nonneg _) (norm_le_pi_norm _ _)
    simp
  rw [Trace.Motion.field,wardVector,single_dotProduct,one_mul]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul,norm_smul,norm_mul,Pi.norm_single,norm_one,mul_one,
    Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  have hx := norm_le_pi_norm x 0
  linarith only [hlen,mul_le_mul_of_nonneg_right hx (norm_nonneg x)]

theorem speed_bound {i : Separate.Test} (b : Spacing) (s : Sizes a u h m)
    (hi : FixedRadius ν i h) {x : Fin i.n → Site} (hx : x ∈ Tail.points ν a i) (j : Fin i.n) :
    ‖rescale a b (direction a x) j‖ ≤ b.val * horizon a u := by
  have ha : 0 < a.val := a.property
  have hb : 0 < b.val := b.property
  have hu := s.positive
  have hx' : ‖latticePoint a.val (x j)‖ ≤ 1/u := by
    rw [norm_sample_site a]
    exact ((hi a x hx).2 j).trans (one_div_le_one_div_of_le hu s.fixed)
  have hd : ‖direction a x j‖ ≤ a.val * horizon a u := by
    refine (field_bound _).trans ((mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) hx' 2) (by norm_num : (0:ℝ) ≤ 5)).trans ?_)
    rw [div_pow,one_pow,← mul_div_assoc,mul_one]
    exact (div_le_div_of_nonneg_right (by norm_num : (5:ℝ) ≤ 32)
      (sq_nonneg _)).trans s.horizon_bounds.1
  rw [rescale,norm_smul,Real.norm_of_nonneg (div_nonneg hb.le ha.le)]
  exact (mul_le_mul_of_nonneg_left hd (div_nonneg hb.le ha.le)).trans_eq (by field_simp)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special
end
