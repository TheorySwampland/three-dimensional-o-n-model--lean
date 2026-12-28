module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.White.Bubble
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.White.Transport

/-!
# Uniform translation continuity in the squared magnetic mass
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Report

open Critical NonGaussian MeasureTheory
open QFTInfra.LatticeMaximalCorrelation (IsLocalL2 shift incr shift_zero shift_sub shift_shift)
open Shell (mirror mirror_nonneg)
open Displacement.Odd

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {X Y : Observable} {r s : ℕ}

namespace White

open Filter Matrix
open Gaussian (Table Frame)

open Threshold (boxSum_pos twoPoint_nonneg)

private theorem far_budget {C K w X b n R d : ℝ}
    (hC : 0 ≤ C) (hb : 0 ≤ b) (hn : 0 < n) (hR : 0 < R)
    (hw : w*n ≤ R) (hr : R ≤ K*(b+1)) (h : 20*C*K ≤ d*n) :
    2 * (5*w * (C*(X/R^3)/(b+1))) * X ≤ d/2 * (X^2/R^3) := by
  have hu : 20*C*(w*n) ≤ d*n*(b+1) :=
    (mul_le_mul_of_nonneg_left (hw.trans hr) (by positivity : 0 ≤ 20*C)).trans
      ((mul_assoc _ _ _).symm.trans_le (mul_le_mul_of_nonneg_right h (by positivity)))
  have hi : 10*w*C/(b+1) ≤ d/2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    exact le_of_mul_le_mul_right (by linarith only [hu]) hn
  exact (show 2 * (5*w * (C*(X/R^3)/(b+1))) * X = 10*w*C/(b+1)*(X^2/R^3) by ring).trans_le
    (mul_le_mul_of_nonneg_right hi (by positivity))

variable {η L d : ℝ}

theorem difference_small (hν : IsFreeBoundaryState betaChi ν)
    (hη : 0 < η) (hL : 0 < L) (hg : ∀ N, Charge.Regular (boxSum ν) (3/2+η) L N)
    (hd : 0 < d) :
    ∃ n : ℕ, 0 < n ∧ ∀ᶠ r : ℕ in atTop, ∀ x ∈ band r, ∀ y ∈ band r, x-y ∈ box (r/n) →
      (∑ z ∈ band r, (twoPoint ν (z-x)-twoPoint ν (z-y))^2) ≤ d * unit ν (2*(3*r)) := by
  obtain ⟨D,hD,hb⟩ := bubble_le hν hη hL hg
  obtain ⟨K,hK,hsmall⟩ := unit_small hν hη hL hg (by positivity : 0 < d/(8*D))
  let q := 15*K
  let H := 2*q
  let C := pointDecayConstant * (H:ℝ)^3
  have hq : 2 ≤ q := by unfold q; omega
  have hH : 0 < H := by unfold H; omega
  have hC : 0 < C := mul_pos pointDecayConstant_pos (by positivity)
  obtain ⟨n₀,hn₀⟩ := exists_nat_gt (20*C*(H:ℝ)/d)
  let n := max q n₀
  have hn : 0 < n := lt_of_lt_of_le (by omega : 0 < q) (le_max_left _ _)
  have hn' : 20*C*(H:ℝ) ≤ d*n := by
    rw [mul_comm d]
    exact (div_le_iff₀ hd).mp (hn₀.le.trans (Nat.cast_le.mpr (le_max_right _ _)))
  refine ⟨n,hn,?_⟩
  filter_upwards [eventually_ge_atTop q] with r hr x hx y hy hxy
  let R := 2*(3*r)
  let b := R/q
  have hR : q ≤ R := by unfold R; omega
  have hR' : 0 < R := by omega
  obtain ⟨hb₁,_,hb₂,hb₃⟩ := floor_geometry hq hR
  have h₁ : K * (15*b) ≤ R := by
    rw [← mul_assoc, mul_comm K]
    exact hb₂
  have h₂ : r/n ≤ b :=
    (Nat.div_le_div_right (by unfold R; omega : r ≤ R)).trans
      (Nat.div_le_div_left (le_max_left _ _) (by omega))
  have hb' : 0 < b := hb₁
  have hb'' : R ≤ H*b := hb₃
  have hd' : dist (x-y) 0 * (n:ℝ) ≤ R := by
    rw [dist_zero_right]
    refine (mul_le_mul_of_nonneg_right (mem_box_norm.mp hxy) (Nat.cast_nonneg n)).trans ?_
    exact_mod_cast (Nat.div_mul_le_self r n).trans (by unfold R; omega : r ≤ R)
  let M := C * (boxSum ν R / (R:ℝ)^3)
  have hM : 0 ≤ M := by
    have := boxSum_pos hν R
    unfold M
    positivity
  have hx' {u : Site} (hu : u ∈ band r) (z : Site) (hz : z ∈ band r) : z-u ∈ box R :=
    sub_mem_double_box (Finset.mem_sdiff.mp hz).1 (Finset.mem_sdiff.mp hu).1
  have hnM (w : Site) (hw : (b:ℝ) ≤ dist w 0) : twoPoint ν w ≤ M := by
    rw [dist_zero_right] at hw
    exact Threshold.twoPoint_le_density hν hR' hH
      ((show (R:ℝ) ≤ H * (b:ℝ) by exact_mod_cast hb'').trans
        (mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg _)))
  refine (split_row hν (hx' hx) (hx' hy) (Cut.box_subset h₂ hxy) hM hnM).trans ?_
  have hnear : 4 * (∑ z ∈ box (15*b), twoPoint ν z ^ 2) ≤ d/2 * unit ν R := by
    have hm := (hb _ (by omega : 1 ≤ 15*b)).trans
      (mul_le_mul_of_nonneg_left (hsmall _ _ (by omega) h₁) hD.le)
    exact (mul_le_mul_of_nonneg_left hm (by norm_num : (0:ℝ) ≤ 4)).trans_eq
      (by field_simp; ring)
  have hrb : (R:ℝ) ≤ H * ((b:ℝ)+1) :=
    (show (R:ℝ) ≤ H * (b:ℝ) by exact_mod_cast hb'').trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (Nat.cast_nonneg _))
  have hfar := far_budget (X := boxSum ν R) hC.le (Nat.cast_nonneg b)
    (Nat.cast_pos.mpr hn) (Nat.cast_pos.mpr hR') hd' hrb hn'
  exact (add_le_add hnear hfar).trans_eq (by unfold unit; ring)

end White

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Report
end
