module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Axis
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Window.Unit

/-! The pair correlation in magnetic units, bounded by a power with
exponent below three quarters. The constants hold for all rows as long
as the length stays below the correlation length. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Mesh.Rotation

open Stress Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh
open Stress.Fixed.Construction.Mesh.Rotation
open Critical NonGaussian NonGaussian.Threshold StatisticalMechanics.PhaseDiagram
open QFTInfra.Foundation

variable {β : ℝ} {ν : Scaling.Collision.State} {R η c C : ℝ}

theorem _root_.QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row.magneticUnit_sq
    (hν : Row β ν) (hR : 0 < R) :
    magneticUnit ν R ^ 2 = R^3 / boxSum ν (2 * ⌊R⌋₊) := by
  have ht := hν.boxSum_pos (2 * ⌊R⌋₊)
  rw [magneticUnit,Grid.normalization,mul_pow,inv_pow,Real.sq_sqrt (by positivity)]
  field_simp

/-- The distance of two sites in lattice units, attained by one coordinate. -/
private theorem coordinate (z : Site) : ∃ i, ‖z‖ ≤ ((z i).natAbs : ℝ) := by
  obtain ⟨i,hi⟩ := Finite.exists_max fun i => (z i).natAbs
  refine ⟨i,(pi_norm_le_iff_of_nonneg (Nat.cast_nonneg _)).mpr fun j => ?_⟩
  rw [Int.norm_eq_abs,← Int.cast_abs,← Nat.cast_natAbs]
  exact_mod_cast hi j

private theorem profile (hν : Row β ν) (n : ℕ) :
    axial ν n ≤ (pointDecayConstant+1) * boxSum ν (max 1 n) / ((max 1 n : ℕ) : ℝ)^3 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h₀ : axial ν 0 = 1 := by rw [hν.state]; exact free_axial_zero β
    rw [h₀,max_eq_left (Nat.zero_le _),Nat.cast_one,one_pow,div_one]
    nlinarith only [hν.one_le_boxSum 1,pointDecayConstant_pos]
  rw [max_eq_right hn]
  refine (hν.axial_upper hn).trans (div_le_div_of_nonneg_right ?_ (by positivity))
  exact mul_le_mul_of_nonneg_right (by linarith) (hν.boxSum_pos n).le

private theorem power_bound {t s : ℝ} {x : Point 2} (hx : x ≠ 0) (hs : 0 ≤ s) (hs' : s ≤ 2)
    (ht : 0 ≤ t) (h : t * ‖x‖ ≤ 2) : t^s ≤ 16 * radius x ^ (-s) := by
  have hq : 0 < radius x := (norm_pos_iff.mpr hx).trans_le (Collision.norm_le_radius x)
  have hq' : radius x ≤ 2 * ‖x‖ := Collision.Ring.radius_le_two_norm x
  have ht' : t ≤ 4 * (radius x)⁻¹ := by
    rw [← div_eq_mul_inv,le_div_iff₀ hq]
    have := mul_le_mul_of_nonneg_left hq' ht
    linarith
  refine (Real.rpow_le_rpow ht ht' hs).trans ?_
  rw [Real.mul_rpow (by norm_num) (inv_nonneg.mpr hq.le),Real.inv_rpow hq.le,← Real.rpow_neg hq.le]
  refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hq.le _)
  exact (Real.rpow_le_rpow_of_exponent_le (by norm_num) hs').trans_eq (by norm_num)

private theorem inside (hg : Reheat.Growth η c C) (hη : 0 < η) (hc : 0 < c) (hν : Row β ν)
    (hR : 1 ≤ R) (hm : R * Thermal.m β ≤ 1) {q : ℕ} (hq : 1 ≤ q) (hqr : q ≤ ⌊R⌋₊) :
    c * (R/q)^(3/2+min η 1) * boxSum ν q ≤ 8 * boxSum ν ⌊R⌋₊ := by
  have hR₀ : 0 < R := by linarith
  have hq₀ : 0 < (q:ℝ) := Nat.cast_pos.mpr hq
  have hm₀ := m_nonneg (Length.in_band hν.band)
  have hf := Nat.floor_le hR₀.le
  have h := (hg β hν.band q ⌊R⌋₊ hq hqr ((mul_le_mul_of_nonneg_right hf hm₀).trans hm)).1
  rw [← hν.state] at h
  have he : 3/2+min η 1 ≤ 3/2+η := by linarith only [min_le_left η 1]
  have he' : 3/2+min η 1 ≤ 3 := by linarith only [min_le_right η 1]
  have he₀ : 0 ≤ 3/2+min η 1 := by linarith only [lt_min hη one_pos]
  have hr : 1 ≤ (⌊R⌋₊:ℝ)/q := (one_le_div hq₀).mpr (Nat.cast_le.mpr hqr)
  have hR' : R/q ≤ 2*((⌊R⌋₊:ℝ)/q) := by
    rw [← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ hq₀.le
    have h₁ := (Nat.lt_floor_add_one R).le
    have h₂ : (1:ℝ) ≤ ⌊R⌋₊ := Nat.one_le_cast.mpr (hq.trans hqr)
    linarith
  have hp : (R/q)^(3/2+min η 1) ≤ 8*((⌊R⌋₊:ℝ)/q)^(3/2+η) := by
    refine (Real.rpow_le_rpow (by positivity) hR' he₀).trans ?_
    rw [Real.mul_rpow zero_le_two (by positivity)]
    refine mul_le_mul ?_ (Real.rpow_le_rpow_of_exponent_le hr he) (by positivity) (by norm_num)
    exact (Real.rpow_le_rpow_of_exponent_le one_le_two he').trans_eq (by norm_num)
  have hx : 0 ≤ boxSum ν q := (hν.boxSum_pos q).le
  have h₃ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp hc.le) hx
  change c * _ * boxSum ν q ≤ boxSum ν ⌊R⌋₊ at h
  linarith only [h,h₃]

/-- The pair estimate with fixed constants, for every row and every
length below the correlation length. -/
theorem pairBound (hg : Reheat.Growth η c C) (hη : 0 < η) (hc : 0 < c) :
    ∃ p K : ℝ, 0 < p ∧ p < 3/4 ∧ 0 < K ∧ ∀ (β : ℝ) (ν : Scaling.Collision.State), Row β ν →
      ∀ R : ℝ, 1 ≤ R → R * Thermal.m β ≤ 1 → PairBound ν R p K := by
  have he := lt_min hη one_pos
  have he' := min_le_right η 1
  have hD := pointDecayConstant_pos
  let A := 8*(pointDecayConstant+1)/c
  have hA : 0 < A := by positivity
  refine ⟨3/4-min η 1/2,8*pointDecayConstant+16*A,by linarith,by linarith,by positivity,?_⟩
  intro β ν hν R hR hm x y hxy
  have hR₀ : 0 < R := by linarith
  have hxy' := sub_ne_zero.mpr hxy
  let r := ⌊R⌋₊
  have hr : 1 ≤ r := Nat.le_floor (by exact_mod_cast hR)
  have hr₀ : 0 < (r:ℝ) := Nat.cast_pos.mpr hr
  have hX := hν.boxSum_pos r
  have hrad : 0 ≤ radius (x-y) ^ (-2*(3/4-min η 1/2)) :=
    Real.rpow_nonneg ((norm_nonneg _).trans (Collision.norm_le_radius _)) _
  obtain ⟨i,hi⟩ := coordinate (site R x - site R y)
  let n := ((site R x - site R y) i).natAbs
  have hz : twoPoint ν (site R x - site R y) ≤ axial ν n := hν.twoPoint_le_axial _ i
  have hu : magneticUnit ν R ^ 2 ≤ R^3 / boxSum ν r := by
    rw [hν.magneticUnit_sq hR₀]
    exact div_le_div_of_nonneg_left (by positivity) hX (hν.boxSum_mono (by omega))
  have hv := mul_le_mul hu hz (hν.twoPoint_nonneg _) (by positivity)
  refine hv.trans ?_
  rcases le_or_gt (max 1 n) r with hq | hq
  · let q := max 1 n
    have hq₁ : 1 ≤ q := le_max_left _ _
    have hq₀ : 0 < (q:ℝ) := Nat.cast_pos.mpr hq₁
    have hg' := inside hg hη hc hν hR hm hq₁ hq
    have ht : 0 < R/q := by positivity
    have hd : R/q*‖x-y‖ ≤ 2 := by
      have h₁ := site_gap hR₀ x y
      have h₂ : (n:ℝ) ≤ q := Nat.cast_le.mpr (le_max_right _ _)
      have h₃ : (1:ℝ) ≤ q := Nat.one_le_cast.mpr hq₁
      rw [le_inv_mul_iff₀ hR₀] at h₁
      rw [div_mul_eq_mul_div,div_le_iff₀ hq₀]
      exact h₁.trans (by linarith only [hi,h₂,h₃,show ((((site R x - site R y) i).natAbs : ℕ) : ℝ) = n from rfl])
    have hs := power_bound hxy' (s := 2*(3/4-min η 1/2)) (by linarith) (by linarith) ht.le hd
    have hk : R^3/boxSum ν r * axial ν n ≤ A * (R/q)^(2*(3/4-min η 1/2)) := by
      refine (mul_le_mul_of_nonneg_left (profile hν n) (by positivity)).trans ?_
      have hsum : (R/q)^(2*(3/4-min η 1/2)) * (R/q)^(3/2+min η 1) = (R/q)^3 := by
        rw [← Real.rpow_add ht,show 2*(3/4-min η 1/2)+(3/2+min η 1) = ((3:ℕ):ℝ) by push_cast; ring,
          Real.rpow_natCast]
      have hw : 0 < (R/q)^(2*(3/4-min η 1/2)) := Real.rpow_pos_of_pos ht _
      have hj := mul_le_mul_of_nonneg_left hg' (mul_nonneg (by linarith : 0 ≤ pointDecayConstant+1) hw.le)
      have hl : R^3/boxSum ν r * ((pointDecayConstant+1)*boxSum ν q/(q:ℝ)^3) =
          (pointDecayConstant+1)*((R/q)^3*boxSum ν q)/boxSum ν r := by
        field_simp
      change R^3/boxSum ν r * ((pointDecayConstant+1)*boxSum ν q/(q:ℝ)^3) ≤ _
      rw [hl,div_le_iff₀ hX,← hsum,show A*(R/q)^(2*(3/4-min η 1/2))*boxSum ν r =
        (pointDecayConstant+1)*(R/q)^(2*(3/4-min η 1/2))*(8*boxSum ν r)/c by
          change 8*(pointDecayConstant+1)/c*_*_ = _; ring,le_div_iff₀ hc]
      linarith only [hj]
    refine hk.trans ((mul_le_mul_of_nonneg_left hs hA.le).trans ?_)
    rw [← neg_mul]
    nlinarith only [hrad,mul_nonneg hD.le hrad,hA,hD]
  have hn : r ≤ n := by
    rcases lt_max_iff.mp hq with h | h <;> omega
  have ha := (hν.axial_antitone hn).trans (hν.axial_upper hr)
  refine (mul_le_mul_of_nonneg_left ha (by positivity)).trans ?_
  have hR' : R ≤ 2*r := by
    have h₁ := (Nat.lt_floor_add_one R).le
    have h₂ : (1:ℝ) ≤ r := Nat.one_le_cast.mpr hr
    change R ≤ (r:ℝ)+1 at h₁
    linarith
  have hl : R^3/boxSum ν r * (pointDecayConstant*boxSum ν r/(r:ℝ)^3) =
      pointDecayConstant*(R/r)^3 := by field_simp
  have hj : (R/r)^3 ≤ 8 :=
    (pow_le_pow_left₀ (by positivity) ((div_le_iff₀ hr₀).mpr hR') 3).trans_eq (by norm_num)
  rw [hl]
  nlinarith only [mul_le_mul_of_nonneg_left hj hD.le,mul_nonneg hD.le hrad,mul_nonneg hA.le hrad,hA]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Mesh.Rotation
end
