module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Arm.Gram

/-! A pointwise estimate on the entries of the true inverse
suffices to invert the nearby finite Gram matrix. The dimension
factor is paid before any formal order is selected. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Arm

open Meet.Graph (Entries inverse_difference inverse_radius)
open WordJet (Direction testNorm realNorm realNorm_eq)
open Finset PowerSeries
open scoped Matrix

variable {ι : Type} [Fintype ι] [DecidableEq ι]
    {A B U : Matrix ι ι ℝ} {K δ : ℝ}
local notation "n" => (Fintype.card ι : ℝ)

private theorem vanishes (hU : U * A = 1)
    (hu : Entries realNorm U K) (he : Entries realNorm (A-B) δ)
    (hs : n^2*K*δ ≤ 1/2) {x : ι → ℝ} (hx : B *ᵥ x = 0) : x = 0 := by
  funext i
  let : Nonempty ι := ⟨i⟩
  obtain ⟨j,_,hj⟩ := exists_max_image (univ : Finset ι) (fun l => |x l|) univ_nonempty
  have h₀ : (U * (A-B)) *ᵥ x = x := by
    rw [mul_sub,hU,Matrix.sub_mulVec,Matrix.one_mulVec,← Matrix.mulVec_mulVec,hx,
      Matrix.mulVec_zero,sub_zero]
  have hr : |x j| ≤ n * ((n*(K*δ))*|x j|) := by
    conv_lhs => rw [← h₀,Matrix.mulVec,dotProduct]
    refine (abs_sum_le_sum_abs ..).trans (le_trans (sum_le_sum
      (g := fun _ => n*(K*δ)*|x j|) (fun k _ => ?_)) ?_)
    · rw [abs_mul]
      have ht := hu.mul he j k
      rw [realNorm_eq] at ht
      exact mul_le_mul ht (hj k (mem_univ k)) (abs_nonneg _)
        ((abs_nonneg _).trans ht)
    rw [sum_const,card_univ,nsmul_eq_mul]
  have hm := mul_le_mul_of_nonneg_right hs (abs_nonneg (x j))
  have hi : |x i| ≤ 0 := by linarith only [hr,hm,hj i (mem_univ i)]
  exact abs_nonpos_iff.mp hi

theorem nearby (hU : U * A = 1)
    (hu : Entries realNorm U K) (he : Entries realNorm (A-B) δ)
    (hs : n^2*K*δ ≤ 1/2) :
    B⁻¹ * B = 1 ∧ Entries realNorm B⁻¹ (2*K) := by
  have hd : IsUnit B.det := by
    rw [← Matrix.isUnit_iff_isUnit_det,← Matrix.mulVec_injective_iff_isUnit]
    intro x y hxy
    exact sub_eq_zero.mp (vanishes hU hu he hs (x := x-y)
      (by rw [Matrix.mulVec_sub,hxy,sub_self]))
  exact ⟨B.nonsing_inv_mul hd,inverse_radius (B.mul_nonsing_inv hd) hU hu he hs⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Arm
end
