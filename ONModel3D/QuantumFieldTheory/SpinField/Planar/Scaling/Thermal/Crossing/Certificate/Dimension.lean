module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Certificate.Expand
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Certificate.Value
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Homogeneous coordinates on an interval with endpoints measured in
twentieths. In particular this parametrization includes both endpoints.
The magnetic dimension is expanded before either of the spin tests. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Certificate

open Finset

structure Coordinates (A : Form) (t x y : ℝ) : Prop where
  left : 0 ≤ x
  right : 0 ≤ y
  point : (A.a : ℝ) * x + A.b * y = 20 * t
  unit : (A.c : ℝ) * x + A.d * y = 1

variable {A : Form} {t x y Δ : ℝ} {h : ℕ}

theorem coordinates {a b : ℕ} (hab : a < b) (ha : a ≤ 20*t) (hb : 20*t ≤ b) :
    ∃ x y, Coordinates ⟨a,b,1,1⟩ t x y := by
  have hp : 0 < (b : ℝ) - a := sub_pos.mpr (by exact_mod_cast hab)
  refine ⟨(b - 20*t) / (b-a), (20*t-a) / (b-a), div_nonneg (sub_nonneg.mpr hb) hp.le,
    div_nonneg (sub_nonneg.mpr ha) hp.le, ?_, ?_⟩
  · dsimp only
    field_simp
    ring
  · simp only [Nat.cast_one, one_mul, ← add_div]
    exact (div_eq_iff hp.ne').mpr (by ring)

theorem dimension_coordinates (hh : 10 < h) (h₁ : 1 / 2 ≤ Δ) (h₂ : Δ ≤ h / 20) :
    ∃ x y, Coordinates (dimension h) Δ x y := by
  apply coordinates hh
  · norm_num
    linarith
  · linarith

theorem mon_nonneg {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (k n : ℕ) : 0 ≤ mon k n x y :=
  mul_nonneg (pow_nonneg hx _) (pow_nonneg hy _)

theorem Coordinates.expand (hp : Coordinates A t x y) {i : ℕ} (hi : i ≤ 11) :
    (∑ n ∈ range 12, (↑(20^(11-i) * weight A i 11 n) : ℝ) * mon 11 n x y) =
    20^11 * t^i := by
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_assoc]
  rw [← mul_sum, weight_value, hp.point, hp.unit, one_pow, mul_one,
    min_eq_right hi, mul_pow, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hi]

theorem Coordinates.sum_pos (hp : Coordinates A t x y) {f : ℕ → ℝ}
    (hf : ∀ j < 12, 0 < f j) :
    0 < ∑ j ∈ range 12, f j * mon 11 j x y := by
  apply sum_pos' (fun j hj => mul_nonneg (hf j (mem_range.mp hj)).le
    (mon_nonneg hp.left hp.right _ _))
  rcases hp.left.eq_or_lt with hx | hx
  · have hy : 0 < y := hp.right.lt_of_ne fun hy => by
      have := hp.unit
      simp [← hx, ← hy] at this
    exact ⟨11, by simp, mul_pos (hf 11 (by decide)) (by simp [mon, pow_pos hy])⟩
  exact ⟨0, by simp, mul_pos (hf 0 (by decide)) (by simp [mon, pow_pos hx])⟩

theorem dimCoeff_value (C : Table) (a b : ℕ) (hd : Coordinates (dimension h) Δ x y) :
    (∑ n ∈ range 12, (dimCoeff C h a b n : ℝ) * mon 11 n x y) =
    20^11 * ∑ c ∈ range (12-a-b), (C a b c : ℝ) * Δ^c := by
  simp only [dimCoeff, total_value, Int.cast_mul, Int.ofNat_eq_natCast, Int.cast_natCast, sum_mul]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun c hc => ?_
  have hi : c ≤ 11 := by have := mem_range.mp hc; omega
  simp only [mul_assoc]
  rw [← mul_sum, hd.expand hi]
  ring

def slice (C : Table) (h n : ℕ) (E l : ℝ) : ℝ :=
  ∑ a ∈ range 12, ∑ b ∈ range (12-a),
    (dimCoeff C h a b n : ℝ) * (if a % 2 = 0 then 1 else Real.sqrt 2) * E^a * l^b

theorem slice_value (C : Table) (E l : ℝ) (hd : Coordinates (dimension h) Δ x y) :
    (∑ n ∈ range 12, slice C h n E l * mon 11 n x y) =
    20^11 * polynomial C Δ E l := by
  simp only [slice, polynomial, sum_mul]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun b _ => ?_
  calc
    _ = (∑ n ∈ range 12, (dimCoeff C h a b n : ℝ) * mon 11 n x y) *
        (if a % 2 = 0 then 1 else Real.sqrt 2) * E^a * l^b := by
      simp only [sum_mul]
      exact sum_congr rfl fun _ _ => by ring
    _ = _ := by
      rw [dimCoeff_value C a b hd]
      simp only [sum_mul, mul_sum]
      exact sum_congr rfl fun _ _ => by ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Certificate
end
