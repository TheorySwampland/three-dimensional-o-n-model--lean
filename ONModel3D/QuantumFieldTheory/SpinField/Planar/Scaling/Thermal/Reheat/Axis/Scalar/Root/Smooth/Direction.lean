module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Reflection
import UniqueCFT.Field.TwoPointGeometry
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.Tactic.Linarith

/-! A common orthogonal direction separates the heights of a finite
configuration. One dilation then leaves a fixed gap between all heights. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Smooth

open Matrix Filter QFTInfra.Foundation
open QFTModel.Ising3D.QuantumFieldTheory (radius)
open NonGaussian.Harmonic.Pair (axisPoint)
open scoped Topology

variable {n : ℕ} {y : Config 2 n}

private theorem separating (hi : Function.Injective y) :
    ∃ v : Point 2, v ≠ 0 ∧ Function.Injective (fun i => v ⬝ᵥ y i) := by
  let I := Option {p : Fin n × Fin n // p.1 ≠ p.2}
  let u : I → Point 2
    | none => axisPoint 1
    | some p => y p.val.1 - y p.val.2
  have hu : ∀ i, u i ≠ 0 := by
    rintro (_|p)
    · exact NonGaussian.Harmonic.Pair.axis_ne one_pos
    exact sub_ne_zero.mpr (hi.ne p.property)
  let f : I → Module.Dual ℝ (Point 2) := fun i =>
    ⟨⟨fun v => v ⬝ᵥ u i,fun x z => add_dotProduct x z _⟩,fun r v => smul_dotProduct r v _⟩
  obtain ⟨v,hv⟩ := Module.Dual.exists_forall_ne_zero_of_forall_exists f
    fun i => ⟨u i,mt (dotProduct_self_eq_zero (v := u i)).mp (hu i)⟩
  refine ⟨v,fun he => hv none (by rw [he,map_zero]),fun i j he => ?_⟩
  by_contra hn
  refine hv (some ⟨(i,j),hn⟩) ?_
  change v ⬝ᵥ (y i - y j) = 0
  exact (dotProduct_sub ..).trans (sub_eq_zero.mpr he)

theorem exists_direction (hi : Function.Injective y) :
    ∃ O : Stress.Tensor, O.transpose * O = 1 ∧
      Function.Injective (fun i => (O *ᵥ y i) 0) := by
  obtain ⟨v,hv,hsv⟩ := separating hi
  have h₁ : radius (axisPoint 1) = 1 := by simp [radius,axisPoint,Fin.sum_univ_three]
  obtain ⟨A,hA,hv'⟩ := UniqueCFT.exists_orthogonal_direction h₁ hv
  have hu : A *ᵥ axisPoint 1 = A.transpose 0 := by
    funext i
    simp [axisPoint,mulVec]
  refine ⟨A.transpose,by rw [transpose_transpose]; exact mul_eq_one_comm.mp hA,fun i j he => hsv ?_⟩
  change A.transpose 0 ⬝ᵥ y i = A.transpose 0 ⬝ᵥ y j at he
  change v ⬝ᵥ y i = v ⬝ᵥ y j
  rw [← hv',hu,smul_dotProduct,smul_dotProduct,he]

theorem height_gap (hi : Function.Injective (fun i => y i 0)) :
    ∃ r > (0:ℝ), ∀ i j, i ≠ j → 8 < |(r⁻¹ • y i) 0 - (r⁻¹ • y j) 0| := by
  have hp (i j : Fin n) : ∀ᶠ r : ℝ in 𝓝[>] 0, i ≠ j → 8 * r < |y i 0 - y j 0| := by
    by_cases he : i = j
    · exact .of_forall fun _ hn => (hn he).elim
    have hn := abs_pos.mpr (sub_ne_zero.mpr (hi.ne he))
    filter_upwards [Ioo_mem_nhdsGT (div_pos hn (by norm_num : (0:ℝ) < 8))] with r hr _
    linarith [hr.2]
  obtain ⟨r,hr,h⟩ := ((eventually_mem_nhdsWithin : ∀ᶠ r : ℝ in 𝓝[>] 0, r ∈ Set.Ioi 0).and
    (eventually_all.mpr fun i => eventually_all.mpr (hp i))).exists
  refine ⟨r,hr,fun i j hij => ?_⟩
  have hr' : 0 < r := hr
  rw [Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,← mul_sub,abs_mul,
    abs_of_pos (inv_pos.mpr hr'),lt_inv_mul_iff₀ hr',mul_comm]
  exact h i j hij

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Smooth
