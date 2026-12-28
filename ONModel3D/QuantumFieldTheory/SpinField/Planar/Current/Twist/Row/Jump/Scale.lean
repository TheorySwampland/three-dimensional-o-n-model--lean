module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Jump.Compress

/-! The small window needs an ordinary row sum bound. Sliding
gives it directly, with exponent two on enlarging the radius. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Jump

open Critical StatisticalMechanics.PhaseDiagram Decay.Radial
open Scaling.Thermal Scaling.Thermal.Length
open NonGaussian (betaChi)
open NonGaussian.Bridge (response)

variable {β : ℝ} {t L : ℕ} {z : Site} {D : Finset Site}

theorem scale (hβ : β ∈ Set.Ioc 0 betaChi) (ht : 1 ≤ t) (hL : 1 ≤ L) :
    X β (L*t) ≤ (L:ℝ)^2 * slidingConstant * X β t := by
  have hp : 0 < (t:ℝ) := Nat.cast_pos.mpr ht
  have h := free_regular hβ
  have hu := sliding_of_reflection h.reflection h.symmetric h.nonneg ht
    (Nat.le_mul_of_pos_left t hL)
  rw [Nat.cast_mul, div_le_iff₀ (by positivity)] at hu
  change X β (L*t) ≤ slidingConstant * (X β t / (t:ℝ)^2) * ((L:ℝ)*t)^2 at hu
  refine hu.trans_eq ?_
  field_simp

variable {I E : Type} [Fintype I] [Fintype E] (G : NonGaussian.Bridge.Graph I E)
    (q : I → ℝ) (P : Site → I)

theorem upper (hβ : β ∈ Set.Ioc 0 betaChi) (ht : 1 ≤ t)
    (hD : (t:ℝ)^3 ≤ D.card) (hi : ∀ i ∈ D, i-z ∈ box (3*t))
    (hh : ∀ i ∈ D, ∀ j ∈ D, response G q (P i) (P j) ≤ 2 * spinTwoPoint (XY.freeState β) (j-i))
    (i : Site) (hx : i ∈ D) :
    (∑ j ∈ D, response G q (P i) (P j)) ≤
      (72 * slidingConstant * (X β t / (t:ℝ)^3)) * D.card := by
  have he : (∑ j ∈ D, response G q (P i) (P j)) ≤ 2 * X β (6*t) := by
    change _ ≤ 2 * ∑ j ∈ box (6*t), spinTwoPoint (XY.freeState β) j
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum_of_injOn (fun j => j-i)
      (fun _ _ _ _ h => sub_left_inj.mp h) ?_ (hh i hx)
      (fun _ _ _ => mul_nonneg zero_le_two ((free_regular hβ).nonneg _))
    refine Finset.image_subset_iff.mpr fun j hj => mem_box_iff.mpr ?_
    have hy := rad_add_le (j-z) (-(i-z))
    rw [rad_neg, ← sub_eq_add_neg, sub_sub_sub_cancel_right] at hy
    have h₁ := mem_box_iff.mp (hi i hx)
    have h₂ := mem_box_iff.mp (hi j hj)
    omega
  have hp : 0 < (t:ℝ) := Nat.cast_pos.mpr ht
  have hs := slidingConstant_pos
  have hv := positive hβ t
  refine he.trans ((mul_le_mul_of_nonneg_left (scale hβ ht (by decide : 1 ≤ 6)) zero_le_two).trans ?_)
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hD (by positivity))
  push_cast
  field_simp
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Jump
