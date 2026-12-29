module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.White.Rows.Transport
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The near and distant scales use constants fixed before choosing
the temperature. Each bound reads only radii up to the diameter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.White

open Critical NonGaussian MeasureTheory Filter
open Collision (State)
open Length.Return (Active)
open Stress.Fixed.Construction.Displacement.Report.White (unit floor_geometry)

open Stress.Fixed.Construction.Displacement.Report
open Stress.Fixed.Construction.Displacement.Report.White (band)

variable {d η L : ℝ}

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

theorem unit_small (hη : 0 < η) (L : ℝ) {e : ℝ} (he : 0 < e) :
    ∃ K : ℕ, 2 ≤ K ∧ ∀ {ν : State}, Active ν → ∀ r R : ℕ, 1 ≤ r → K*r ≤ R →
      Charge.Regular (boxSum ν) (3/2+η) L R → unit ν r ≤ e * unit ν R := by
  have ht := (tendsto_rpow_atTop (by positivity : 0 < 2*η)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨K,hK,h⟩ := ((eventually_ge_atTop 2).and
    (ht.eventually (eventually_ge_atTop (L^2/e)))).exists
  change L^2/e ≤ (K:ℝ)^(2*η) at h
  refine ⟨K,hK,fun {_} hν r R hr hR hg => ?_⟩
  have hrR := (Nat.le_mul_of_pos_left r (by omega : 0 < K)).trans hR
  have hr' : 0 < (r:ℝ) := Nat.cast_pos.mpr hr
  have hR' : 0 < (R:ℝ) := Nat.cast_pos.mpr (hr.trans hrR)
  have hk : 0 < (K:ℝ) := Nat.cast_pos.mpr (by omega)
  have hq : (r:ℝ)/R ≤ (K:ℝ)⁻¹ := by
    rw [div_le_iff₀ hR', le_inv_mul_iff₀ hk]
    exact_mod_cast hR
  refine (unit_bound hν hg hr hrR).trans
    (mul_le_mul_of_nonneg_right ?_ (unit_pos hν (hr.trans hrR)).le)
  refine (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (by positivity) hq (by positivity : 0 ≤ 2*η)) (sq_nonneg L)).trans ?_
  rw [Real.inv_rpow hk.le,← div_eq_mul_inv,div_le_iff₀ (by positivity),mul_comm]
  exact (div_le_iff₀ he).mp h


theorem difference_small (hη : 0 < η) (hL : 0 < L) (hd : 0 < d) :
    ∃ n : ℕ, 0 < n ∧ ∀ᶠ r : ℕ in atTop, ∀ {ν : State}, Active ν →
      (∀ N ≤ 2*(3*r), Charge.Regular (boxSum ν) (3/2+η) L N) →
      ∀ x ∈ band r, ∀ y ∈ band r, x-y ∈ box (r/n) →
      (∑ z ∈ band r, (twoPoint ν (z-x)-twoPoint ν (z-y))^2) ≤ d * unit ν (2*(3*r)) := by
  obtain ⟨D,hD,hb⟩ := bubble_le hη hL
  obtain ⟨K,hK,hsmall⟩ := unit_small hη L (by positivity : 0 < d/(8*D))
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
  filter_upwards [eventually_ge_atTop q] with r hr ν hν hg x hx y hy hxy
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
    have := (show 0 < boxSum ν R from Critical.susceptibility_pos hν.regular.nonneg _)
    unfold M
    positivity
  have hx' {u : Site} (hu : u ∈ band r) (z : Site) (hz : z ∈ band r) : z-u ∈ box R :=
    sub_mem_double_box (Finset.mem_sdiff.mp hz).1 (Finset.mem_sdiff.mp hu).1
  have hnM (w : Site) (hw : (b:ℝ) ≤ dist w 0) : twoPoint ν w ≤ M := by
    rw [dist_zero_right] at hw
    exact Length.Ratio.Window.point_density hν hR' hH
      ((show (R:ℝ) ≤ H * (b:ℝ) by exact_mod_cast hb'').trans
        (mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg _)))
  refine (split_row hν (hx' hx) (hx' hy) (Cut.box_subset h₂ hxy) hM hnM).trans ?_
  have hnear : 4 * (∑ z ∈ box (15*b), twoPoint ν z ^ 2) ≤ d/2 * unit ν R := by
    have hu : 15*b ≤ R := (Nat.le_mul_of_pos_left _ (by omega : 0 < K)).trans h₁
    have hm := (hb hν _ (by omega : 1 ≤ 15*b) (hg _ hu)).trans
      (mul_le_mul_of_nonneg_left (hsmall hν _ _ (by omega) h₁ (hg R le_rfl)) hD.le)
    exact (mul_le_mul_of_nonneg_left hm (by norm_num : (0:ℝ) ≤ 4)).trans_eq
      (by field_simp; ring)
  have hrb : (R:ℝ) ≤ H * ((b:ℝ)+1) :=
    (show (R:ℝ) ≤ H * (b:ℝ) by exact_mod_cast hb'').trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (Nat.cast_nonneg _))
  have hfar := far_budget (X := boxSum ν R) hC.le (Nat.cast_nonneg b)
    (Nat.cast_pos.mpr hn) (Nat.cast_pos.mpr hR') hd' hrb hn'
  exact (add_le_add hnear hfar).trans_eq (by unfold unit; ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.White
end
