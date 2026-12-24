module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge.Kernel.Axis
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge.Kernel.Cube
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Quantitative extraction of the axial lower bound from a regular
outer radius. One integer dilation works for all the large regular
radii, without a dyadic or divisibility assumption. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge

open Filter MeasureTheory

variable {β : ℝ} [IsBoundaryPhase β]
  {ν : ProbabilityMeasure (SpinConfiguration 2)} {R r N : ℕ} {ε C : ℝ}

theorem axial_lower_of_half (hν : IsFreeBoundaryState β ν) (hr : r ≤ R)
    (h : mass ν r ≤ mass ν R / 2) :
    mass ν R / (box R).card / 2 ≤ axial ν r := by
  have hs := Finset.sum_sdiff (f := kernel ν) (Critical.Cut.box_subset hr)
  change ∑ x ∈ box R \ box r, kernel ν x + mass ν r = mass ν R at hs
  have ht : ∑ x ∈ box R \ box r, kernel ν x ≤ (box R).card * axial ν r := by
    refine (Finset.sum_le_card_nsmul _ _ (axial ν r) fun x hx =>
      kernel_le_axial_of_notMem hν (Finset.mem_sdiff.mp hx).2).trans ?_
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (Finset.card_le_card Finset.sdiff_subset)) (axial_nonneg hν r)
  rw [div_right_comm,div_le_iff₀ (Nat.cast_pos.mpr (Cube.card_pos R))]
  linarith only [hs,ht,h]

theorem Regular.half (h : Regular (mass ν) ε C R) (hν : IsFreeBoundaryState β ν)
    (hε : 0 < ε) (hC : 1 ≤ C) (hN : 0 < N) (hpow : 2*C ≤ (N : ℝ)^ε)
    (hr : 0 < r) (hsmall : N*r ≤ R) : mass ν r ≤ mass ν R / 2 := by
  have hrR := (Nat.le_mul_of_pos_left r hN).trans hsmall
  have hR := hr.trans_le hrR
  have hratio : (r : ℝ) / R ≤ 1 / (N : ℝ) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,mul_comm]
    exact_mod_cast hsmall
  have hl := Real.rpow_le_rpow (by positivity) hratio hε.le
  rw [Real.div_rpow zero_le_one (by positivity),Real.one_rpow] at hl
  have hc : C * ((r : ℝ) / R)^ε ≤ 1 / 2 := by
    refine (mul_le_mul_of_nonneg_left hl (zero_le_one.trans hC)).trans ?_
    rw [← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity),one_mul,mul_comm]
    exact hpow
  exact (h r hr hrR).trans ((mul_le_mul_of_nonneg_right hc (mass_pos hν R).le).trans_eq
    (by ring))

theorem exists_dilation (hε : 0 < ε) (C : ℝ) :
    ∃ N : ℕ, 0 < N ∧ 2*C ≤ (N : ℝ)^ε := by
  have ht : Tendsto (fun n : ℕ => (n : ℝ)^ε) atTop atTop :=
    (tendsto_rpow_atTop hε).comp tendsto_natCast_atTop_atTop
  exact ((eventually_gt_atTop 0).and (ht.eventually_ge_atTop (2*C))).exists

theorem exists_inner_radius (hN : 0 < N) (hR : 14*N ≤ R) :
    ∃ r : ℕ, 0 < r ∧ 14*r ≤ R ∧ N*(14*r) ≤ R ∧ R ≤ (28*N)*r := by
  let r := R / (14*N)
  have hd : 0 < 14*N := by positivity
  have hr : 1 ≤ r := (Nat.le_div_iff_mul_le hd).mpr (by simpa using hR)
  have hl : N*(14*r) ≤ R := by
    rw [← mul_assoc,mul_comm N 14]
    exact Nat.mul_div_le _ _
  refine ⟨r,hr,(Nat.le_mul_of_pos_left _ hN).trans hl,hl,?_⟩
  have hu := (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self r)
  calc
    R ≤ (r+1)*(14*N) := hu.le
    _ ≤ 2*r*(14*N) := Nat.mul_le_mul_right _ (by omega)
    _ = _ := by ring

theorem axial_lower_regular (hν : IsFreeBoundaryState β ν)
    (hε : 0 < ε) (hC : 1 ≤ C) :
    ∃ L : ℕ, 0 < L ∧ ∀ R, L ≤ R → Regular (mass ν) ε C R →
      ∃ r : ℕ, 0 < r ∧ 14*r ≤ R ∧ R ≤ L*r ∧
        mass ν R / (box R).card / 2 ≤ axial ν (14*r) := by
  obtain ⟨N,hN,hpow⟩ := exists_dilation hε C
  refine ⟨28*N,by positivity,?_⟩
  intro R hR h
  obtain ⟨r,hr,hrR,hsmall,hu⟩ := exists_inner_radius hN (R := R) (by omega)
  exact ⟨r,hr,hrR,hu,axial_lower_of_half hν hrR
    (h.half hν hε hC hN hpow (by positivity) hsmall)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge
