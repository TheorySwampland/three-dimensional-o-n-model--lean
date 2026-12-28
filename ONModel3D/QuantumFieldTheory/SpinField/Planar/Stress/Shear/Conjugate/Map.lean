module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Special.Covariance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Contraction
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Special.Exterior
import Mathlib.Tactic.Module

/-! The axial ball automorphism obtained by composing the special
motion with a dilation and a translation. Its image avoids the center
provided the original word misses one prescribed point. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation QFTInfra.CFT
open Filter Stress.Geometry Matrix
open scoped Topology ContDiff RealInnerProductSpace

namespace Insertion.Radial
namespace Conjugate

open WardFlux.Chart (den move)

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ t : ℝ} {u : Point 2} {j : Fin 3}
    {m n : ℕ} {x : Config 2 n} {y : Config 2 m}

def stretch (t : ℝ) : ℝ := 1 - t ^ 2

def shift (j : Fin 3) (t : ℝ) (u : Point 2) : Point 2 :=
  stretch t • move j t u - t • axis j

theorem difference (j : Fin 3) (t : ℝ) (u : Point 2) :
    den j t u - radius (u - t • axis j) ^ 2 = stretch t * (1 - radius u ^ 2) := by
  rw [WardFlux.Chart.distance_shift, den, stretch]
  ring

theorem gap (ht : 0 < stretch t) (hu : radius u < 1) (j : Fin 3) :
    radius (u - t • axis j) ^ 2 < den j t u := by
  rw [← sub_pos, difference]
  exact mul_pos ht (sub_pos.mpr (pow_lt_one₀ (Real.sqrt_nonneg _) hu two_ne_zero))

theorem den_pos (ht : 0 < stretch t) (hu : radius u < 1) (j : Fin 3) : 0 < den j t u :=
  (sq_nonneg _).trans_lt (gap ht hu j)

private theorem shifted (hd : 0 < den j t u) :
    shift j t u = (den j t u)⁻¹ • (stretch t • u -
      (t * (1 - 2 * t * u j + radius u ^ 2)) • axis j) := by
  rw [shift, move]
  funext k
  simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  field_simp
  unfold den stretch
  ring

private theorem shifted_norm (j : Fin 3) (t : ℝ) (u : Point 2) :
    radius (stretch t • u - (t * (1 - 2 * t * u j + radius u ^ 2)) • axis j) ^ 2 =
      den j t u * radius (u - t • axis j) ^ 2 := by
  have he : (axis (d := 2) j) ⬝ᵥ axis j = 1 := by
    rw [← radius_sq, WardFlux.Chart.radius_axis, one_pow]
  have hf : u ⬝ᵥ axis j = u j := by simp [axis]
  have hg : axis j ⬝ᵥ u = u j := (dotProduct_comm _ _).trans hf
  rw [WardFlux.Chart.distance_shift u j t]
  simp only [radius_sq, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, he, hf, hg, den, stretch]
  ring

theorem shift_sq (hd : 0 < den j t u) :
    radius (shift j t u) ^ 2 = radius (u - t • axis j) ^ 2 / den j t u := by
  rw [shifted hd, radius_smul (inv_pos.mpr hd).le, mul_pow, shifted_norm]
  field_simp

theorem shift_inversion (hu : u ≠ 0) (hd : 0 < den j t u) (hn : u ≠ t • axis j) :
    inversion (shift j t u) = shift j t (inversion u) := by
  have hp := radius_pos (sub_ne_zero.mpr hn)
  rw [inversion, shift_sq hd, shifted hd, shift, WardFlux.Chart.move_inversion hu, inversion]
  funext k
  simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  field_simp
  rw [WardFlux.Chart.distance_shift]
  unfold stretch
  ring

theorem shift_inj (ht : 0 < stretch t) (j : Fin 3) {u v : Point 2} (hu : u ≠ 0) (hv : v ≠ 0)
    (he : shift j t u = shift j t v) : u = v := by
  have hm (a : Point 2) (ha : a ≠ 0) :
      move j t a = inversion (inversion a - t • axis j) := by
    simpa only [inv_twice] using WardFlux.Chart.move_inversion (inv_ne ha) j t
  rw [shift, shift, sub_left_inj, smul_right_inj ht.ne', hm u hu, hm v hv] at he
  exact inv_injective (sub_left_inj.mp (inv_injective he))

/-- Exclude the one center sent to zero by the axial automorphism. -/
def Avoids (j : Fin 3) (t : ℝ) (x : Config 2 n) : Prop := ∀ k, x k ≠ t • axis j

theorem shift_good (ht : 0 < stretch t) (hx : Good x) (ha : Avoids j t x) :
    Good (shift j t ∘ x) := by
  refine ⟨fun a b h => hx.1 (shift_inj ht j (hx.2.1 a) (hx.2.1 b) h), ?_, ?_⟩
  · intro k he
    have hp : 0 < radius (shift j t (x k)) ^ 2 := by
      rw [shift_sq (den_pos ht (hx.2.2 k) j)]
      exact div_pos (sq_pos_of_pos (radius_pos (sub_ne_zero.mpr (ha k))))
        (den_pos ht (hx.2.2 k) j)
    change shift j t (x k) = 0 at he
    rw [he] at hp
    simp [radius] at hp
  · intro k
    have hp : radius (shift j t (x k)) ^ 2 < 1 := by
      rw [shift_sq (den_pos ht (hx.2.2 k) j), div_lt_one (den_pos ht (hx.2.2 k) j)]
      exact gap ht (hx.2.2 k) _
    exact lt_of_pow_lt_pow_left₀ 2 zero_le_one (by simpa using hp)

end Conjugate
end Insertion.Radial

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
