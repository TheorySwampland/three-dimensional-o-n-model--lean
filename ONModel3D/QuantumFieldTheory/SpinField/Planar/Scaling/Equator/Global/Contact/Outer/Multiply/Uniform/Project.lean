module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Edge.Region
import Mathlib.Tactic.FieldSimp

/-! The uniform-vector projection on a finite register and its local action
on the full region. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply

open Matrix UniqueCFT.Entropy Loop.Time.Light
open scoped Matrix.Norms.L2Operator

def uniformProject (I : Type*) [Fintype I] : Matrix I I ℂ :=
  Matrix.of fun _ _ => (Fintype.card I : ℂ)⁻¹

@[simp]
theorem uniformProject_apply {I : Type*} [Fintype I] (x y : I) :
    uniformProject I x y = (Fintype.card I : ℂ)⁻¹ :=
  rfl

theorem uniformProject_star (I : Type*) [Fintype I] :
    star (uniformProject I) = uniformProject I := by
  ext x y
  simp [Matrix.star_apply]

theorem uniformProject_mul (I : Type*) [Fintype I] [Nonempty I] :
    uniformProject I * uniformProject I = uniformProject I := by
  ext x y
  have h : (Fintype.card I : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [Matrix.mul_apply,uniformProject_apply,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  field_simp

theorem uniformProject_mulVec {I : Type*} [Fintype I] (f : I → ℂ) (x : I) :
    (uniformProject I *ᵥ f) x = (∑ y, f y) / (Fintype.card I : ℂ) := by
  rw [Matrix.mulVec_apply_eq_sum]
  simp only [uniformProject_apply,← Finset.mul_sum,div_eq_mul_inv]
  exact mul_comm _ _

theorem norm_uniformProject_le (I : Type*) [Fintype I] [DecidableEq I] [Nonempty I] :
    ‖uniformProject I‖ ≤ 1 := by
  have h : ‖uniformProject I‖ * ‖uniformProject I‖ = ‖uniformProject I‖ := by
    rw [← l2_opNorm_conjTranspose_mul_self]
    change ‖star (uniformProject I) * uniformProject I‖ = ‖uniformProject I‖
    rw [uniformProject_star,uniformProject_mul]
  by_contra! hc
  have ht := mul_lt_mul_of_pos_right hc (zero_lt_one.trans hc)
  rw [one_mul,h] at ht
  exact (lt_irrefl _) ht

variable {α : Type*} [DecidableEq α] {F D : Finset α}
local notation "Pattern" => UniqueCFT.Entropy.Pattern

def uniformOnRegion (hF : F ⊆ D) :
    EuclideanSpace ℂ (Pattern D) →L[ℂ] EuclideanSpace ℂ (Pattern D) :=
  Wave.onRegion hF (uniformProject (Pattern F))

theorem uniformOnRegion_star (hF : F ⊆ D) : star (uniformOnRegion hF) = uniformOnRegion hF := by
  rw [uniformOnRegion,← Edge.regionHom_apply,← map_star,uniformProject_star]

theorem uniformOnRegion_mul (hF : F ⊆ D) :
    uniformOnRegion hF * uniformOnRegion hF = uniformOnRegion hF := by
  rw [uniformOnRegion,← Edge.regionHom_apply,← map_mul,uniformProject_mul]

theorem norm_uniformOnRegion_le (hF : F ⊆ D) : ‖uniformOnRegion hF‖ ≤ 1 := by
  rw [uniformOnRegion,Edge.norm_onRegion]
  exact norm_uniformProject_le _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply
end
