module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.White.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.White.Bubble
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Input
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Fact
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Row

/-! Densities and increments of one layer record, in every row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Displacement.Report

open Stress Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Construction.Displacement Stress.Fixed.Construction.Displacement.Report

section

variable {β : ℝ}

open Critical NonGaussian MeasureTheory
open QFTInfra.LatticeMaximalCorrelation (IsLocalL2 shift incr shift_zero shift_sub shift_shift)
open Shell (mirror mirror_nonneg)
open Displacement.Odd

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {X Y : Observable} {r s : ℕ}

namespace White
open Stress.Fixed.Construction.Displacement.Report.White

open Filter Matrix
open Gaussian (Table Frame)

open Threshold (boxSum_pos boxSum_mono twoPoint_nonneg)

variable {η L e : ℝ} {R : ℕ}

theorem unit_pos (hν : Row β ν) (hr : 0 < r) :
    0 < unit ν r := div_pos (pow_pos (hν.boxSum_pos _) _) (by positivity)

theorem unit_bound (hν : Row β ν)
    (hg : Charge.Regular (boxSum ν) (3/2+η) L R) (hr : 1 ≤ r) (hR : r ≤ R) :
    unit ν r ≤ L^2 * ((r:ℝ)/R)^(2*η) * unit ν R := by
  have hr' : 0 < (r:ℝ) := Nat.cast_pos.mpr hr
  have hR' : 0 < (R:ℝ) := Nat.cast_pos.mpr (hr.trans hR)
  have he := pow_le_pow_left₀ (hν.boxSum_pos _).le (hg r hr hR) 2
  have hx : (((r:ℝ)/R)^(3/2+η))^2 = ((r:ℝ)/R)^3 * ((r:ℝ)/R)^(2*η) := by
    rw [← Real.rpow_mul_natCast (by positivity), show (3/2+η)*((2:ℕ):ℝ)=3+2*η by
      push_cast; ring, Real.rpow_add (by positivity), show (3:ℝ)=((3:ℕ):ℝ) by norm_num,
      Real.rpow_natCast]
  rw [mul_pow,mul_pow,hx] at he
  refine (div_le_div_of_nonneg_right he (pow_nonneg hr'.le 3)).trans_eq ?_
  unfold unit
  field_simp

theorem unit_small (hν : Row β ν)
    (hη : 0 < η) (_hL : 0 < L)
    (hg : ∀ N, Charge.Regular (boxSum ν) (3/2+η) L N) (he : 0 < e) :
    ∃ K : ℕ, 2 ≤ K ∧ ∀ r R : ℕ, 1 ≤ r → K*r ≤ R → unit ν r ≤ e * unit ν R := by
  have ht := (tendsto_rpow_atTop (by positivity : 0 < 2*η)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨K,hK,h⟩ := ((eventually_ge_atTop 2).and
    (ht.eventually (eventually_ge_atTop (L^2/e)))).exists
  change L^2/e ≤ (K:ℝ)^(2*η) at h
  refine ⟨K,hK,fun r R hr hR => ?_⟩
  have hrR := (Nat.le_mul_of_pos_left r (by omega : 0 < K)).trans hR
  have hr' : 0 < (r:ℝ) := Nat.cast_pos.mpr hr
  have hR' : 0 < (R:ℝ) := Nat.cast_pos.mpr (hr.trans hrR)
  have hk : 0 < (K:ℝ) := Nat.cast_pos.mpr (by omega)
  have hq : (r:ℝ)/R ≤ (K:ℝ)⁻¹ := by
    rw [div_le_iff₀ hR', le_inv_mul_iff₀ hk]
    exact_mod_cast hR
  refine (unit_bound hν (hg R) hr hrR).trans
    (mul_le_mul_of_nonneg_right ?_ (unit_pos hν (hr.trans hrR)).le)
  refine (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (by positivity) hq (by positivity : 0 ≤ 2*η)) (sq_nonneg L)).trans ?_
  rw [Real.inv_rpow hk.le,← div_eq_mul_inv,div_le_iff₀ (by positivity),mul_comm]
  exact (div_le_iff₀ he).mp h

end White

end

section

variable {β : ℝ}

open Critical NonGaussian MeasureTheory
open QFTInfra.LatticeMaximalCorrelation (IsLocalL2 shift incr shift_zero shift_sub shift_shift)
open Shell (mirror mirror_nonneg)
open Displacement.Odd

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {X Y : Observable} {r s : ℕ}

namespace White
open Stress.Fixed.Construction.Displacement.Report.White

open Filter Matrix
open Gaussian (Table Frame)

open Threshold (boxSum_pos boxSum_mono twoPoint_nonneg)

variable {K R : ℕ}

theorem bubble_trivial (hν : Row β ν) (r : ℕ) :
    (∑ x ∈ box r, twoPoint ν x ^ 2) ≤ boxSum ν r ^ 2 := by
  have h (x : Site) (hx : x ∈ box r) : twoPoint ν x ≤ boxSum ν r :=
    Finset.single_le_sum (f := twoPoint ν) (fun y _ => hν.twoPoint_nonneg y) hx
  rw [sq (boxSum _ _)]
  conv_rhs => rhs; unfold boxSum
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun x hx => ?_
  rw [sq]
  exact mul_le_mul_of_nonneg_right (h x hx) (hν.twoPoint_nonneg _)

theorem outside (hν : Row β ν)
    (hr : 0 < r) (hk : 0 < K) (hc : r ≤ K*R) {x : Site} (hx : x ∉ box R) :
    twoPoint ν x ≤ pointDecayConstant * (K:ℝ)^3 * (boxSum ν r / (r:ℝ)^3) := by
  have hl : (R:ℝ) < ‖x‖ := lt_of_not_ge (fun h => hx (mem_box_norm.mpr h))
  exact hν.twoPoint_le_density hr hk
    ((show (r:ℝ) ≤ K * (R:ℝ) by exact_mod_cast hc).trans
      (mul_le_mul_of_nonneg_left hl.le (Nat.cast_nonneg K)))

theorem bubble_step (hν : Row β ν)
    (hr : 0 < r) (hk : 0 < K) (hc : r ≤ K*R) (hR : R ≤ r) :
    (∑ x ∈ box r, twoPoint ν x ^ 2) ≤ (∑ x ∈ box R, twoPoint ν x ^ 2) +
      pointDecayConstant * (K:ℝ)^3 * unit ν r := by
  have hs := Cut.box_subset hR
  rw [← Finset.sum_sdiff hs (f := fun x => twoPoint ν x ^ 2),add_comm]
  refine add_le_add_right ?_ _
  let q := pointDecayConstant * (K:ℝ)^3 * (boxSum ν r / (r:ℝ)^3)
  have hp : 0 ≤ q := by
    have := pointDecayConstant_pos
    have := hν.boxSum_pos r
    unfold q
    positivity
  calc
    _ ≤ ∑ x ∈ box r \ box R, q * twoPoint ν x := by
      refine Finset.sum_le_sum fun x hx => ?_
      rw [sq]
      exact mul_le_mul_of_nonneg_right
        (outside hν hr hk hc (Finset.mem_sdiff.mp hx).2) (hν.twoPoint_nonneg _)
    _ ≤ ∑ x ∈ box r, q * twoPoint ν x :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
        (fun _ _ _ => mul_nonneg hp (hν.twoPoint_nonneg _))
    _ = _ := by
      rw [← Finset.mul_sum]
      change q * boxSum ν r = _
      unfold q unit
      ring

/-- The full squared two-point mass at every scale. -/
theorem bubble_le (hν : Row β ν) {η L : ℝ} (hη : 0 < η)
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

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Displacement.Report
end
