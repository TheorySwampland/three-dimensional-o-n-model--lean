module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Axis.Interval
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Axis.Relative

/-! On a full relative growth history for the charge-two susceptibility,
the ratio of its axial amplitude to the ordinary box density is bounded
above by a multiple of each earlier ratio. The bound gives a fixed
dilation separating the two endpoint amplitudes. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field

open Filter NonGaussian Threshold Qualification Budget
open IntegerCharge.Growth.History
open Scaling.Record.Axis (both_of_charge_history harmonic_history density_upper)
open Critical (slidingConstant slidingConstant_pos)

variable {ν : State} {δ A : ℝ}

private theorem ratio_log (hν : IsFreeBoundaryState betaChi ν)
    (hδ : 0 < δ) (hA : 1 ≤ A)
    (hy : ∀ j : ℕ, Charge.Regular (Charge.mass ν) δ A (2^j)) :
    ∃ D : ℝ, ∀ i j : ℕ, i ≤ j →
      density ν i - charge ν i ≤ density ν j - charge ν j + D := by
  obtain ⟨η,B,_,hη,_,hB,_,hx,_⟩ :=
    both_of_charge_history hν hδ hA (Eventually.of_forall hy)
  obtain ⟨C,hC,hb⟩ := harmonic_history hν hδ hA
  obtain ⟨D,_,hd⟩ := IntegerCharge.Growth.History.ratio hν
    (by norm_num : (0 : ℝ) ≤ 2) (by norm_num)
  refine ⟨D + Real.logb 2 B + Real.logb 2 C,fun i j hij => ?_⟩
  have hl : smooth (charge ν) 2 i ≤ Real.logb 2 C + charge ν i := by
    refine smooth_le_iff.mpr fun l hli => ?_
    have ht := Long.Range.regular_log (amplitude_pos hν) hC (hb _ (hy i)) hli
    have hn := sub_nonneg.mpr (Nat.cast_le.mpr hli : (l : ℝ) ≤ i)
    unfold charge
    linarith only [ht,hn,mul_nonneg hδ.le hn]
  have hu : smooth (density ν) 2 j ≤ Real.logb 2 B + density ν j := by
    refine smooth_le_iff.mpr fun l hlj => ?_
    have he : Charge.Regular (boxSum ν) (-(-(3/2+η))) B (2^j) := by
      rw [neg_neg]
      exact hx _
    have ht := Long.Range.regular_log (boxSum_pos hν) hB he hlj
    have hn := sub_nonneg.mpr (Nat.cast_le.mpr hlj : (l : ℝ) ≤ j)
    unfold density mass
    linarith only [ht,hn,mul_nonneg hη.le hn]
  have ht := hd i j hij
  unfold loss at ht
  linarith only [ht,hl,hu,le_smooth (density ν) 2 i,le_smooth (charge ν) 2 j]

/-- The same pair of radii is used in both factors. This comparison
needs only the dyadic outer radii of the charge history. -/
theorem harmonic_ratio (hν : IsFreeBoundaryState betaChi ν)
    (hδ : 0 < δ) (hA : 1 ≤ A)
    (hy : ∀ j : ℕ, Charge.Regular (Charge.mass ν) δ A (2^j)) :
    ∃ C : ℝ, 0 < C ∧ ∀ i j : ℕ, i ≤ j →
      amplitude ν (2^j) * boxDensity ν (2^i) ≤
        C * boxDensity ν (2^j) * amplitude ν (2^i) := by
  obtain ⟨D,hd⟩ := ratio_log hν hδ hA hy
  refine ⟨(2 : ℝ)^D,by positivity,fun i j hij => ?_⟩
  have hb (k : ℕ) := amplitude_pos hν (2^k)
  have hx (k : ℕ) := boxDensity_pos hν (by positivity : 0 < (2 : ℕ)^k)
  apply (Real.logb_le_logb one_lt_two (mul_pos (hb j) (hx i))
    (mul_pos (mul_pos (by positivity) (hx j)) (hb i))).mp
  rw [Real.logb_mul (hb j).ne' (hx i).ne',Real.logb_mul (mul_pos (by positivity) (hx j)).ne' (hb i).ne',
    Real.logb_mul (by positivity) (hx j).ne',Real.logb_rpow (by norm_num) (by norm_num),
    log_density hν,log_density hν]
  change charge ν j + density ν i ≤ D + density ν j + charge ν i
  linarith only [hd i j hij]

/-- One dilation makes the outer charge amplitude and the ordinary
density as small as requested, while retaining a lower density bound. -/
theorem harmonic_drop (hν : IsFreeBoundaryState betaChi ν)
    (hδ : 0 < δ) (hA : 1 ≤ A)
    (hy : ∀ j : ℕ, Charge.Regular (Charge.mass ν) δ A (2^j))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ k : ℕ, ∃ c : ℝ, 0 < c ∧ ∀ i : ℕ,
      amplitude ν (2^(i+k)) ≤ ε * amplitude ν (2^i) ∧
      c * boxDensity ν (2^i) ≤ boxDensity ν (2^(i+k)) ∧
      boxDensity ν (2^(i+k)) ≤ ε * boxDensity ν (2^i) := by
  obtain ⟨C,hC,h⟩ := harmonic_ratio hν hδ hA hy
  have hs := slidingConstant_pos
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt
    ((C+1) * slidingConstant / ε) (by norm_num : (1 : ℝ) < 2)
  have hb : (C+1) * slidingConstant / (2:ℝ)^k ≤ ε := by
    rw [div_le_iff₀ (by positivity), mul_comm ε]
    exact (div_le_iff₀ hε).mp hk.le
  have ht : slidingConstant / (2:ℝ)^k ≤ ε := (div_le_div_of_nonneg_right
    (le_mul_of_one_le_left hs.le (le_add_of_nonneg_left hC.le))
    (by positivity)).trans hb
  have ht' : C * (slidingConstant / (2:ℝ)^k) ≤ ε := by
    rw [← mul_div_assoc]
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right zero_le_one) hs.le) (by positivity)).trans hb
  refine ⟨k,(((2 : ℝ)^k)^3)⁻¹,by positivity,fun i => ?_⟩
  have hij : i ≤ i+k := Nat.le_add_right ..
  have hir : (2 : ℕ)^i ≤ 2^(i+k) := Nat.pow_le_pow_right (by decide) hij
  have hi := boxDensity_pos hν (by positivity : 0 < (2 : ℕ)^i)
  have hu := density_upper hν (show 0 < (2:ℕ)^i by positivity) hir
  rw [show ((↑((2:ℕ)^i) : ℝ)/↑((2:ℕ)^(i+k))) = (1 : ℝ)/2^k by
    push_cast; rw [pow_add]; field_simp,← mul_div_assoc, mul_one] at hu
  refine ⟨?_,?_,hu.trans (mul_le_mul_of_nonneg_right ht hi.le)⟩
  · apply le_of_mul_le_mul_right _ hi
    refine (h i (i+k) hij).trans ?_
    have he := (mul_le_mul_of_nonneg_left hu hC.le)
    rw [← mul_assoc] at he
    exact (mul_le_mul_of_nonneg_right (he.trans (mul_le_mul_of_nonneg_right ht' hi.le))
      (amplitude_pos hν _).le).trans_eq (by ring)
  · rw [boxDensity,boxDensity]
    push_cast
    rw [pow_add (2 : ℝ),mul_pow]
    refine le_trans ?_ (div_le_div_of_nonneg_right (boxSum_mono hν hir) (by positivity))
    exact le_of_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field
