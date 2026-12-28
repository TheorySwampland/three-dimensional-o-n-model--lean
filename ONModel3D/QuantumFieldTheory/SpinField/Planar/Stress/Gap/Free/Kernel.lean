module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Free.Trace
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Free.Quadratic
import Mathlib.Tactic.Ring

/-!
# The three-dimensional Newton kernel on coordinate lines
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Free

open Filter Tier
open scoped Topology InnerProductSpace

variable {f g : Space → ℝ} {x y : Space} {a b : ℝ} {i : Fin 3}

theorem line_distance (x y : Space) (i : Fin 3) (r : ℝ) :
    dist (x + r • basis i) y ^ 2 =
      dist x y ^ 2 + (2 * ((x-y) i)) * r + 1*r^2 := by
  rw [dist_eq_norm,dist_eq_norm,add_sub_right_comm,norm_add_sq_real,
    real_inner_smul_right,norm_smul,basis_unit,Real.norm_eq_abs,mul_one,sq_abs]
  simp [basis,EuclideanSpace.inner_single_right]
  ring

theorem TraceAt.distance (x y : Space) : TraceAt (fun t => dist t y ^ 2) x 6 := by
  refine ⟨fun _ => 2*1,fun i => ?_,by norm_num⟩
  simp_rw [line_distance]
  exact Second.quadratic _ _ _

theorem TraceAt.kernel (h : x ≠ y) : TraceAt (fun t => (dist t y)⁻¹) x 0 := by
  let p := dist x y ^ 2
  have hp : 0 < p := sq_pos_of_pos (dist_pos.mpr h)
  refine ⟨fun i => (3*((x-y) i)^2 - p)*p^(-(5 : ℝ)/2),?_,?_⟩
  · intro i
    have he (r : ℝ) : (dist (x + r • basis i) y)⁻¹ =
        (p + (2*((x-y) i))*r + 1*r^2)^(-(1 : ℝ)/2) := by
      unfold p
      rw [← line_distance,neg_div,Real.rpow_neg (sq_nonneg _),← Real.sqrt_eq_rpow,
        Real.sqrt_sq dist_nonneg]
    simp_rw [he]
    exact Second.root _ _ hp
  · rw [← Finset.sum_mul,Finset.sum_sub_distrib,← Finset.mul_sum,
      ← EuclideanSpace.real_norm_sq_eq,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
    unfold p
    rw [dist_eq_norm,sub_self,zero_mul]

theorem TraceAt.coordinate (x y : Space) (i : Fin 3) :
    TraceAt (fun t => t i - y i) x 0 := by
  refine ⟨fun _ => 0,fun j => ?_,by simp⟩
  have he (r : ℝ) : (x + r • basis j) i - y i =
      x i - y i + basis j i * r + 0*r^2 := by
    rw [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
    ring
  simp_rw [he]
  simpa only [mul_zero] using Second.quadratic (x i-y i) (basis j i) 0

theorem TraceAt.coordinate_sq (x y : Space) (i : Fin 3) :
    TraceAt (fun t => (t i - y i)^2) x 2 := by
  refine ⟨fun j => 2 * (basis j i)^2,?_,?_⟩
  · intro j
    have he (r : ℝ) : ((x + r • basis j) i - y i)^2 =
        (x i-y i)^2 + (2*(x i-y i)*basis j i)*r + (basis j i)^2*r^2 := by
      rw [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
      ring
    simp_rw [he]
    exact Second.quadratic _ _ _
  · simp [basis,PiLp.single_apply]


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Free
end
