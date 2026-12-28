module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Axis.Plateau
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Axis.Ratio
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Axis.Transfer
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Prefix
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Result

/-! A one-sided comparison of the volume times the squared charge
amplitude already suffices for the three-halves magnetic history.
Consequently the power gain of the prefix maximum survives at each
specified radius, even before proving a strict relative exponent. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Axis

open NonGaussian Threshold Qualification Long.Range
open IntegerCharge.Growth.History (State)
open IntegerCharge.Growth (prefixMaximum prefixMaximum_attained box_and_bubble_growth)

variable {ν : State} {M : ℝ}

theorem amplitude_record (hν : IsFreeBoundaryState betaChi ν) (hM : 0 < M) {j : ℕ}
    (h : ∀ i ≤ j, volumeWeight ν i ≤ M * volumeWeight ν j) :
    Charge.Regular (amplitude ν) (-(3/2)) ((2 : ℝ)^(3/2 : ℝ) * Real.sqrt M) (2^j) := by
  apply (regular_iff_weight (by positivity)).mpr
  rw [mul_assoc]
  refine (weight_le_dyadicWeight (amplitude_pos hν) (amplitude_antitone hν)
    (by norm_num : (0 : ℝ) ≤ 3/2) j).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  unfold dyadicWeight
  refine Finset.sup'_le _ _ (fun i hi => ?_)
  have hs := h i (Finset.mem_Iic.mp hi)
  apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) (amplitude_pos hν _).le)
  rw [mul_pow,mul_pow,amplitude,amplitude,Real.sq_sqrt (Charge.axial_nonneg hν _),
    Real.sq_sqrt (Charge.axial_nonneg hν _), Real.sq_sqrt hM.le,
    ← Real.rpow_mul_natCast (by positivity),
    show (3/2 : ℝ) * (↑(2:ℕ) : ℝ) = 3 by norm_num,Real.rpow_ofNat,div_pow,
    div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  unfold volumeWeight at hs
  exact hs.trans_eq (by ring)

theorem history_of_weight (hν : IsFreeBoundaryState betaChi ν) (hM : 0 < M)
    (h : ∀ i j : ℕ, i ≤ j → volumeWeight ν i ≤ M * volumeWeight ν j) :
    ∃ B : ℝ, 0 < B ∧ ∀ R : ℕ, Charge.Regular (boxSum ν) (3/2) B R := by
  obtain ⟨D,hd⟩ := mass_of_harmonic hν (by norm_num : (0 : ℝ) ≤ 3/2) (by norm_num)
    (show 0 < (2 : ℝ)^(3/2 : ℝ) * Real.sqrt M by positivity)
  apply lower_of_dyadic hν (by norm_num : (0 : ℝ) ≤ 3/2) (D := D)
  intro i j hij
  have hh := hd j (amplitude_record hν hM (fun t ht => h t j ht)) i hij
  rwa [show (3-3/2 : ℝ) = 3/2 by norm_num] at hh

theorem prefix_at_radius {B : ℝ} {R : ℕ}
    (hR : 1 ≤ R) (hh : Charge.Regular (boxSum ν) (3/2) B R) :
    prefixMaximum ν R ≤ B * (boxSum ν R / (R : ℝ)^(3/2 : ℝ)) := by
  obtain ⟨r,hr,hrR,ht⟩ := prefixMaximum_attained ν hR
  have hp : 0 < (r : ℝ) := Nat.cast_pos.mpr hr
  rw [ht,div_le_iff₀ (by positivity)]
  exact (hh r hr hrR).trans_eq (by
    rw [Real.div_rpow hp.le (Nat.cast_nonneg R)]
    ring)

theorem lower_of_weight (hν : IsFreeBoundaryState betaChi ν) (hM : 0 < M)
    (h : ∀ i j : ℕ, i ≤ j → volumeWeight ν i ≤ M * volumeWeight ν j) :
    ∃ ε c : ℝ, 0 < ε ∧ 0 < c ∧ ∀ R : ℕ, 1 ≤ R →
      c * (R : ℝ)^(3/2+ε) ≤ boxSum ν R := by
  obtain ⟨B,hB,hb⟩ := history_of_weight hν hM h
  obtain ⟨ε,c,_,hε,hc,_,he⟩ := box_and_bubble_growth ν hν
  refine ⟨ε,min 1 (c/B),hε,by positivity,fun R hR => ?_⟩
  rcases eq_or_lt_of_le hR with h₁|h₁
  · subst R
    simpa only [Nat.cast_one,Real.one_rpow,mul_one] using
      (min_le_left (1:ℝ) (c/B)).trans (one_le_boxSum hν 1)
  have hp : 0 < (R : ℝ) := Nat.cast_pos.mpr hR
  have hu := (he R h₁).1.trans (prefix_at_radius hR (hb R))
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)] at hu
  refine (mul_le_mul_of_nonneg_right (min_le_right ..) (by positivity)).trans ?_
  rw [div_mul_eq_mul_div, div_le_iff₀' hB, Real.rpow_add hp]
  exact le_trans (le_of_eq (by ring)) hu

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Axis
