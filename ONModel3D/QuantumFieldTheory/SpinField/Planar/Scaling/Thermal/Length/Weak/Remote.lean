module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Boundary
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Twist.Main

/-! A point at distance at least a quarter of the scale from the
pin set has magnetization bounded by the square root of the same-row
density. The constants depend only on the standard twist bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak

open Critical NonGaussian NonGaussian.Bridge
open Stress.Fixed.Construction.WallGate (ExteriorPin exteriorPin)
open Ring.Patch (fixed)

variable {β C : ℝ} {s N : ℕ}

theorem remote (hp : ExteriorPin C) (hC : 0 ≤ C) (hb : β ∈ Set.Ioc 0 betaChi)
    (hs : 1 ≤ s) (x : ↥(box N)) (S : Finset ↥(box N))
    (hS : ∀ i ∈ S, (s:ℝ) ≤ 4 * ‖i.val-x.val‖) :
    fixed (freeGraph hb.1.le (box N)) x S ≤
      Real.sqrt (88^3 * (1 + C)) * level β s := by
  let m := fixed (freeGraph hb.1.le (box N)) x S
  have hX := positive hb s
  have hn : 0 < (s : ℝ) := Nat.cast_pos.mpr hs
  have he : 0 < 88^3 * (1 + C) := by positivity
  apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) (level_pos hb hs).le)
  rw [mul_pow, Real.sq_sqrt he.le, level_sq hb, ← mul_div_assoc, le_div_iff₀ (by positivity)]
  change m ^ 2 * (s:ℝ)^3 ≤ _
  rcases lt_or_ge s 44 with hl|hl
  · have hu : m^2 ≤ (1:ℝ)^2 :=
      pow_le_pow_left₀ (fixed_nonneg ..) (fixed_le_one ..) _
    have hv : (s:ℝ)^3 ≤ 88^3 :=
      pow_le_pow_left₀ hn.le (by exact_mod_cast (show s ≤ 88 by omega)) _
    have hx : 1 ≤ X β s := one_le_susceptibility (free_regular hb).nonneg s
    refine (mul_le_mul hu hv (by positivity) (by positivity)).trans ?_
    rw [one_pow, one_mul]
    exact (le_mul_of_one_le_right (by norm_num : (0:ℝ) ≤ 88^3)
      (show 1 ≤ 1 + C by linarith)).trans (le_mul_of_one_le_right he.le hx)
  let r := s/44
  have hr : 1 ≤ r := by unfold r; omega
  have hsr : 44 * r ≤ s := by unfold r; omega
  have hr' : s ≤ 88*r := by unfold r; omega
  have hu : ∀ i ∈ S, (11:ℝ)*r ≤ ‖i.val-x.val‖ := by
    intro i hi
    linarith only [hS i hi, show (44:ℝ)*r ≤ s by exact_mod_cast hsr]
  have h := remote_square hp hC hb hr x S hu
  have hv : (s:ℝ)^3 ≤ 88^3 * ((box r).card:ℝ) := by
    exact_mod_cast (show s^3 ≤ 88^3 * (box r).card by
      refine (Nat.pow_le_pow_left hr' 3).trans ?_
      rw [mul_pow]
      exact Nat.mul_le_mul_left _ (cube_le_card_box _))
  calc
    _ ≤ m^2 * (88^3 * ((box r).card:ℝ)) := mul_le_mul_of_nonneg_left hv (sq_nonneg _)
    _ = 88^3 * (m^2 * ((box r).card:ℝ)) := by ring
    _ ≤ 88^3 * (C * X β (2*r)) := mul_le_mul_of_nonneg_left h (by norm_num)
    _ ≤ 88^3 * ((1+C) * X β s) := mul_le_mul_of_nonneg_left
      (mul_le_mul (by linarith) (mono hb (by omega)) (positive hb _).le (by positivity))
      (by norm_num)
    _ = _ := by ring

theorem remote_of_boundedTwist (ht : Current.BoundedTwist) :
    ∃ H : ℝ, 1 ≤ H ∧ ∀ β, ∀ hb : β ∈ Set.Ioc 0 betaChi, ∀ s : ℕ, 1 ≤ s →
      ∀ N : ℕ, ∀ x : ↥(box N), ∀ S : Finset ↥(box N),
      (∀ i ∈ S, (s:ℝ) ≤ 4 * ‖i.val-x.val‖) →
        fixed (freeGraph hb.1.le (box N)) x S ≤ H * level β s := by
  obtain ⟨C,hC,hp⟩ := exteriorPin ht
  refine ⟨_,Real.one_le_sqrt.mpr ?_,fun β hb s hs N => remote hp hC.le hb hs (N := N)⟩
  linarith

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak
