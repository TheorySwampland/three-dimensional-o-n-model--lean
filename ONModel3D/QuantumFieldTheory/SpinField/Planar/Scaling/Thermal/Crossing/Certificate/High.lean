module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Certificate.Dimension
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Certificate.Group
import Mathlib.Data.Nat.Choose.Sum

/-! Above the last individual spin, write l = L + y and E = x + (L + 1 + y).
The total degree bound gives a triangle of 78 coefficients in x and y
for each of the twelve magnetic dimension degrees. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Certificate

open Finset

private def shift (L a b u v : ℕ) : ℕ :=
  a.choose u * weight ⟨L+1,1,L,1⟩ (a-u) (a-u+b) v

private theorem shift_value (L a b : ℕ) (hab : a+b ≤ 11) (x y : ℝ) :
    (∑ u ∈ range 12, ∑ v ∈ range (12-u), (shift L a b u v : ℝ) * x^u * y^v) =
    (x + (L+1+y))^a * (L+y)^b := by
  rw [← sum_subset (range_mono (show a+1 ≤ 12 by omega)) ?_, add_pow, sum_mul]
  · refine sum_congr rfl fun u hu => ?_
    have hu' : u ≤ a := Nat.le_of_lt_succ (mem_range.mp hu)
    rw [← sum_subset (range_mono (show a-u+b+1 ≤ 12-u by omega)) ?_]
    · have h := weight_value ⟨L+1,1,L,1⟩ (a-u) (a-u+b) 1 y
      simp only [mon, one_pow, one_mul, mul_one, Nat.cast_add, Nat.cast_one,
        min_eq_right (show a-u ≤ a-u+b by omega), Nat.add_sub_cancel_left] at h
      rw [show x^u * (L+1+y)^(a-u) * (a.choose u : ℝ) * (L+y)^b =
          (a.choose u : ℝ) * x^u * ((L+1+y)^(a-u) * (L+y)^b) by ring,
        ← h, mul_sum]
      refine sum_congr rfl fun v _ => ?_
      rw [shift, Nat.cast_mul]
      ring
    · intro v _ hv
      have hv' : a-u+b < v := by have := mt mem_range.mpr hv; omega
      simp [shift, weight_zero _ _ _ _ hv']
  · intro u _ hu
    have hu' : a < u := by have := mt mem_range.mpr hu; omega
    simp [shift, Nat.choose_eq_zero_of_lt hu']

private theorem total_zero (k : ℕ) : total (fun _ => 0) k = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [total, ih, add_zero]

private theorem high_eq (C : Table) (h L u v n : ℕ) :
    highCoeff C h L u v n = splitSum (fun a =>
      total (fun b => dimCoeff C h a b n * Int.ofNat (shift L a b u v)) (12-a)) 12 := by
  unfold highCoeff
  congr 1
  funext a
  by_cases hu : u ≤ a
  · rw [ite_eq_left hu]
    congr 1
    funext b
    by_cases hv : v ≤ a-u+b
    · rw [ite_eq_left hv, shift]
    · simp [hv, shift, weight_zero _ _ _ _ (lt_of_not_ge hv)]
  · simp [hu, shift, Nat.choose_eq_zero_of_lt (lt_of_not_ge hu), total_zero]

private theorem swap (F : ℕ → ℕ → ℕ → ℕ → ℝ) :
    (∑ u ∈ range 12, ∑ v ∈ range (12-u), ∑ a ∈ range 12, ∑ b ∈ range (12-a), F u v a b) =
    ∑ a ∈ range 12, ∑ b ∈ range (12-a), ∑ u ∈ range 12, ∑ v ∈ range (12-u), F u v a b := by
  calc
    _ = ∑ u ∈ range 12, ∑ a ∈ range 12, ∑ b ∈ range (12-a), ∑ v ∈ range (12-u), F u v a b := by
      refine sum_congr rfl fun u _ => ?_
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_comm
    _ = _ := by
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_comm

theorem high_value (C : Table) (h L n : ℕ) (x y : ℝ) :
    (∑ u ∈ range 12, ∑ v ∈ range (12-u), value (highCoeff C h L u v n) * x^u * y^v) =
    slice C h n (x + (L+1+y)) (L+y) := by
  simp only [high_eq, splitSum_value, total_value, Int.cast_mul,
    Int.ofNat_eq_natCast, Int.cast_natCast, sum_mul]
  rw [swap, slice]
  refine sum_congr rfl fun a ha => sum_congr rfl fun b hb => ?_
  have hab : a+b ≤ 11 := by
    have := mem_range.mp ha
    have := mem_range.mp hb
    omega
  calc
    _ = (dimCoeff C h a b n : ℝ) * (if a % 2 = 0 then 1 else Real.sqrt 2) *
        ∑ u ∈ range 12, ∑ v ∈ range (12-u), (shift L a b u v : ℝ) * x^u * y^v := by
      simp only [mul_sum]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    _ = _ := by rw [shift_value L a b hab]; ring

theorem high_nonneg {C : Table} {h L : ℕ} {E Δ l : ℝ} (hc : checkHigh C h L = true)
    (hl : (L : ℝ) ≤ l) (hE : l + 1 ≤ E) (hh : 10 < h)
    (h₁ : 1 / 2 ≤ Δ) (h₂ : Δ ≤ h / 20) : 0 ≤ polynomial C Δ E l := by
  obtain ⟨s,t,hd⟩ := dimension_coordinates hh h₁ h₂
  apply nonneg_of_mul_nonneg_right _ (show 0 < (20:ℝ)^11 by norm_num)
  rw [← slice_value C E l hd]
  refine sum_nonneg fun n hn => mul_nonneg ?_ (mon_nonneg hd.left hd.right _ _)
  let x := E - (l+1)
  let y := l - L
  have hx : 0 ≤ x := sub_nonneg.mpr hE
  have hy : 0 ≤ y := sub_nonneg.mpr hl
  have he := high_value C h L n x y
  rw [show x + (L+1+y) = E by unfold x y; ring, show L+y = l by unfold y; ring] at he
  rw [← he]
  refine sum_nonneg fun u hu => sum_nonneg fun v hv =>
    mul_nonneg (mul_nonneg ?_ (pow_nonneg hx _)) (pow_nonneg hy _)
  exact (value_pos (each_iff.mp (each_iff.mp (each_iff.mp hc n (mem_range.mp hn))
    u (mem_range.mp hu)) v (mem_range.mp hv))).le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Certificate
