module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.White.Scale

/-!
# Uniform bubble control from a strict relative susceptibility power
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

open Threshold (boxSum_pos boxSum_mono twoPoint_nonneg)

variable {K R : ℕ}

theorem floor_geometry (hK : 2 ≤ K) (hr : K ≤ r) :
    1 ≤ r/K ∧ r/K < r ∧ K*(r/K) ≤ r ∧ r ≤ 2*K*(r/K) := by
  have hk : 0 < K := by omega
  have hp : 1 ≤ r/K := (Nat.le_div_iff_mul_le hk).mpr (by simpa using hr)
  have hm := Nat.mod_add_div r K
  have hn := Nat.mod_lt r hk
  exact ⟨hp, Nat.div_lt_self (by omega) hK, by omega, by
    rw [mul_assoc]
    have h := Nat.mul_le_mul_left K hp
    rw [mul_one] at h
    omega⟩

theorem bubble_trivial (hν : IsFreeBoundaryState betaChi ν) (r : ℕ) :
    (∑ x ∈ box r, twoPoint ν x ^ 2) ≤ boxSum ν r ^ 2 := by
  have h (x : Site) (hx : x ∈ box r) : twoPoint ν x ≤ boxSum ν r :=
    Finset.single_le_sum (f := twoPoint ν) (fun y _ => twoPoint_nonneg hν y) hx
  rw [sq (boxSum _ _)]
  conv_rhs => rhs; unfold boxSum
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun x hx => ?_
  rw [sq]
  exact mul_le_mul_of_nonneg_right (h x hx) (twoPoint_nonneg hν _)

theorem outside (hν : IsFreeBoundaryState betaChi ν)
    (hr : 0 < r) (hk : 0 < K) (hc : r ≤ K*R) {x : Site} (hx : x ∉ box R) :
    twoPoint ν x ≤ pointDecayConstant * (K:ℝ)^3 * (boxSum ν r / (r:ℝ)^3) := by
  have hl : (R:ℝ) < ‖x‖ := lt_of_not_ge (fun h => hx (mem_box_norm.mpr h))
  exact Threshold.twoPoint_le_density hν hr hk
    ((show (r:ℝ) ≤ K * (R:ℝ) by exact_mod_cast hc).trans
      (mul_le_mul_of_nonneg_left hl.le (Nat.cast_nonneg K)))

theorem bubble_step (hν : IsFreeBoundaryState betaChi ν)
    (hr : 0 < r) (hk : 0 < K) (hc : r ≤ K*R) (hR : R ≤ r) :
    (∑ x ∈ box r, twoPoint ν x ^ 2) ≤ (∑ x ∈ box R, twoPoint ν x ^ 2) +
      pointDecayConstant * (K:ℝ)^3 * unit ν r := by
  have hs := Cut.box_subset hR
  rw [← Finset.sum_sdiff hs (f := fun x => twoPoint ν x ^ 2),add_comm]
  refine add_le_add_right ?_ _
  let q := pointDecayConstant * (K:ℝ)^3 * (boxSum ν r / (r:ℝ)^3)
  have hp : 0 ≤ q := by
    have := pointDecayConstant_pos
    have := boxSum_pos hν r
    unfold q
    positivity
  calc
    _ ≤ ∑ x ∈ box r \ box R, q * twoPoint ν x := by
      refine Finset.sum_le_sum fun x hx => ?_
      rw [sq]
      exact mul_le_mul_of_nonneg_right
        (outside hν hr hk hc (Finset.mem_sdiff.mp hx).2) (twoPoint_nonneg hν _)
    _ ≤ ∑ x ∈ box r, q * twoPoint ν x :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
        (fun _ _ _ => mul_nonneg hp (twoPoint_nonneg hν _))
    _ = _ := by
      rw [← Finset.mul_sum]
      change q * boxSum ν r = _
      unfold q unit
      ring

/-- The full squared two-point mass at every scale. -/
theorem bubble_le (hν : IsFreeBoundaryState betaChi ν) {η L : ℝ} (hη : 0 < η)
    (hL : 0 < L) (hg : ∀ N, Charge.Regular (boxSum ν) (3/2+η) L N) :
    ∃ D : ℝ, 0 < D ∧ ∀ r : ℕ, 1 ≤ r →
      (∑ x ∈ box r, twoPoint ν x ^ 2) ≤ D * (boxSum ν r ^ 2 / (r:ℝ)^3) := by
  obtain ⟨K,hK,hsmall⟩ := unit_small hν hη hL hg (by norm_num : (0:ℝ) < 1/2)
  have hk : 0 < K := by omega
  let T := pointDecayConstant * ((2*K:ℕ):ℝ)^3
  let D := (K:ℝ)^3 + 2*T
  have hT : 0 < T := by have := pointDecayConstant_pos; unfold T; positivity
  have hD : 0 < D := by unfold D; positivity
  refine ⟨D,hD,fun r => ?_⟩
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro hr
    change _ ≤ D * unit ν r
    have hu := unit_pos hν hr
    by_cases h : K ≤ r
    · obtain ⟨h₁,h₂,h₃,h₄⟩ := floor_geometry hK h
      have hb := bubble_step hν hr (by omega : 0 < 2*K) h₄ h₂.le
      have hi := (ih _ h₂ h₁).trans
        (mul_le_mul_of_nonneg_left (hsmall _ _ h₁ h₃) hD.le)
      refine hb.trans ((add_le_add hi le_rfl).trans ?_)
      have ht : T ≤ D/2 := by unfold D; linarith only [show 0 ≤ (K:ℝ)^3 by positivity]
      exact (add_le_add le_rfl (mul_le_mul_of_nonneg_right ht hu.le)).trans_eq (by ring)
    · have h₁ : (r:ℝ)^3 ≤ (K:ℝ)^3 :=
        pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr (by omega)) _
      have h₂ : (r:ℝ)^3 ≤ D := h₁.trans (le_add_of_nonneg_right (by positivity))
      refine (bubble_trivial hν r).trans ?_
      exact (show boxSum ν r ^ 2 = (r:ℝ)^3 * unit ν r from
        (mul_div_cancel₀ _ (by positivity)).symm).trans_le
        (mul_le_mul_of_nonneg_right h₂ hu.le)

end White

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Report
end
