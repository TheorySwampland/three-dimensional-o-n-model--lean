module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Band.Path.Placement
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Product.Split.Geometry
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Product.Split.Geometry

/-! The report radius is a fixed fraction of the current lattice scale.
Centering at any pivot puts every other site beyond the physical
threshold, with the same distance ratio after integer dilation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Band.Path

open Critical
open Meet.Reading Meet.Reading.Orbit
open Meet.Reading.Orbit.Insertion
open Recovery.Layer.Band.Tree (combine)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)

def reportDivisor (r d : ℕ) : ℕ := 8*((6*d+6)*width r+r+1)

def reportIndex (m r d n : ℕ) : ℕ := (width m)^n/reportDivisor r d

private theorem reportDivisor_pos (r d : ℕ) : 0 < reportDivisor r d := by
  unfold reportDivisor
  positivity

private theorem threshold_le (r K d j : ℕ) :
    Product.threshold r K d j ≤ ((6*d+6)*width r+r+1)*(j+1) := by
  rw [Product.threshold,combine]
  have hscale : Geometry.scale (Product.slotCount K d) j ≤ j := Nat.div_le_self ..
  calc
    _ ≤ (6*d+6)*j*width r+r := Nat.add_le_add_right
      (Nat.mul_le_mul_right (width r) (Nat.mul_le_mul_left _ hscale)) _
    _ = ((6*d+6)*width r)*j+r := by ring
    _ ≤ ((6*d+6)*width r)*j+r+((6*d+6)*width r+(r+1)*j+1) := Nat.le_add_right ..
    _ = _ := by ring

theorem reportIndex_ge {m r d n j₀ : ℕ} (h : reportDivisor r d*(j₀+1) ≤ (width m)^n) :
    j₀ ≤ reportIndex m r d n :=
  (Nat.le_div_iff_mul_le (reportDivisor_pos r d)).mpr (by
    rw [mul_comm]
    exact (Nat.mul_le_mul_left _ (Nat.le_succ j₀)).trans h)

private theorem threshold_lt {m r K d n j₀ : ℕ}
    (h : reportDivisor r d*(j₀+1) ≤ (width m)^n) :
    (Product.threshold r K d (reportIndex m r d n):ℝ) < (width m:ℝ)^n/2 := by
  let B := (width m)^n
  let D := reportDivisor r d
  let j := reportIndex m r d n
  have hD : D ≤ B := (Nat.le_mul_of_pos_right _ (Nat.succ_pos j₀)).trans h
  have hj : D*j ≤ B := by simpa only [j,D,reportIndex,mul_comm] using Nat.div_mul_le_self B D
  have hcap : 8*Product.threshold r K d j ≤ 2*B := calc
    _ ≤ D*(j+1) := by
      unfold D reportDivisor
      rw [mul_assoc]
      exact Nat.mul_le_mul_left 8 (threshold_le r K d j)
    _ ≤ _ := by rw [Nat.mul_add,Nat.mul_one,two_mul]; exact Nat.add_le_add hj hD
  have hcap' : (8:ℝ)*Product.threshold r K d j ≤ 2*(width m:ℝ)^n := by
    exact_mod_cast hcap
  have hB : 0 < (width m:ℝ)^n := pow_pos (Nat.cast_pos.mpr (width_pos m)) _
  linarith only [hcap',hB]

theorem report_weight (m r d n N : ℕ) :
    ((width m:ℝ)^n)^N ≤ (reportDivisor r d:ℝ)^N*Orbit.weight N (reportIndex m r d n) := by
  have hb : (width m)^n ≤ reportDivisor r d*(reportIndex m r d n+1) := by
    simpa only [reportIndex,mul_comm] using
      (Nat.lt_mul_div_succ ((width m)^n) (reportDivisor_pos r d)).le
  have hb' : (width m:ℝ)^n ≤ (reportDivisor r d:ℝ)*((reportIndex m r d n:ℝ)+1) := by
    exact_mod_cast hb
  rw [Orbit.weight,← mul_pow]
  exact pow_le_pow_left₀ (by positivity) hb' _

theorem report_decay (m r d n N : ℕ) {W : ℝ} (hW : W ≤ (N:ℝ)) :
    (Orbit.weight N (reportIndex m r d n))⁻¹ ≤
      (reportDivisor r d:ℝ)^N*((width m:ℝ)^(-W))^n := by
  let b := (width m:ℝ)
  have hb : 1 ≤ b := Nat.one_le_cast.mpr (width_pos m)
  have hb₀ := zero_le_one.trans hb
  have hpow : (0:ℝ) < (b^n)^N := pow_pos (pow_pos (zero_lt_one.trans_le hb) _) _
  have hw : 0 < Orbit.weight N (reportIndex m r d n) :=
    zero_lt_one.trans_le (Orbit.weight_one ..)
  calc
    _ ≤ (reportDivisor r d:ℝ)^N*((b^n)^N)⁻¹ := by
      rw [← one_div,← div_eq_mul_inv,div_le_div_iff₀ hw hpow,one_mul]
      exact report_weight m r d n N
    _ = (reportDivisor r d:ℝ)^N*(b^(-(N:ℝ)))^n := by
      rw [Real.rpow_neg hb₀,Real.rpow_natCast,inv_pow,← pow_mul,← pow_mul,Nat.mul_comm n N]
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.rpow_nonneg hb₀ _)
      (Real.rpow_le_rpow_of_exponent_le hb (neg_le_neg hW)) _) (by positivity)

theorem report_gap {m : ℕ} (hm : 1 ≤ m) (r d j₀ : ℕ) :
    ∃ l : ℕ, 1 ≤ l ∧ ∀ n, l ≤ n → reportDivisor r d*(j₀+1) ≤ (width m)^n := by
  have hb : 1 < width m := by unfold width; omega
  obtain ⟨l,hl⟩ := pow_unbounded_of_one_lt (reportDivisor r d*(j₀+1)) hb
  exact ⟨max 1 l,le_max_left _ _,fun n hn =>
    hl.le.trans (pow_le_pow_right₀ hb.le ((le_max_right _ _).trans hn))⟩

theorem report_far_window {q m r d n j₀ K₀ : ℕ} {K : ℝ} {y : Fin q → Site}
    (hK₀ : 4*K ≤ (K₀:ℝ))
    (hy : ∀ i, ‖y i‖ ≤ K*(width m:ℝ)^n)
    (hsep : ∀ i j, i ≠ j → (width m:ℝ)^n/2 ≤ ‖y i-y j‖)
    (hlarge : reportDivisor r d*(j₀+1) ≤ (width m)^n)
    (pivot : Fin q) {w : ℕ} (hw : 0 < w) :
    j₀ ≤ reportIndex m r d n ∧
      (∀ i, i ≠ pivot → (Product.threshold r K₀ d (reportIndex m r d n):ℝ) <
        ‖w • (y i-y pivot)‖) ∧
      (∀ i j, j ≠ pivot → ‖w • (y i-y pivot)‖ ≤ (K₀:ℝ)*‖w • (y j-y pivot)‖) := by
  refine ⟨reportIndex_ge hlarge,?_,?_⟩
  · intro i hi
    have hw₁ : (1:ℝ) ≤ w := Nat.one_le_cast.mpr hw
    rw [Critical.norm_site_smul hw]
    exact (threshold_lt hlarge).trans_le ((hsep i pivot hi).trans
      (le_mul_of_one_le_left (norm_nonneg _) hw₁))
  · intro i j hj
    rw [Critical.norm_site_smul hw,Critical.norm_site_smul hw,mul_left_comm (K₀:ℝ)]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    calc
      _ ≤ ‖y i‖+‖y pivot‖ := norm_sub_le ..
      _ ≤ K*(width m:ℝ)^n+K*(width m:ℝ)^n := add_le_add (hy i) (hy pivot)
      _ = (4*K)*((width m:ℝ)^n/2) := by ring
      _ ≤ (K₀:ℝ)*((width m:ℝ)^n/2) := mul_le_mul_of_nonneg_right hK₀ (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left (hsep j pivot hj) (Nat.cast_nonneg _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Band.Path
end
