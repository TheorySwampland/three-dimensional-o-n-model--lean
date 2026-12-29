module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.White.Bubble
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Ratio.Window.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! A uniform squared two-point estimate on a moving row. A single
outer record pays each of the smaller annuli, so the constant does
not require a simultaneous record at every larger radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.White

open Critical NonGaussian MeasureTheory Filter
open Collision (State)
open Length.Return (Active)
open Stress.Fixed.Construction.Displacement.Report.White (unit floor_geometry)

variable {ν : State} {η L : ℝ} {r R : ℕ}

theorem unit_pos (hν : Active ν) (hr : 0 < r) :
    0 < unit ν r := div_pos (pow_pos (Critical.susceptibility_pos hν.regular.nonneg _) _) (by positivity)

theorem unit_bound (hν : Active ν)
    (hg : Charge.Regular (boxSum ν) (3/2+η) L R) (hr : 1 ≤ r) (hR : r ≤ R) :
    unit ν r ≤ L^2 * ((r:ℝ)/R)^(2*η) * unit ν R := by
  have hr' : 0 < (r:ℝ) := Nat.cast_pos.mpr hr
  have hR' : 0 < (R:ℝ) := Nat.cast_pos.mpr (hr.trans hR)
  have he := pow_le_pow_left₀ (Critical.susceptibility_pos hν.regular.nonneg _).le (hg r hr hR) 2
  have hx : (((r:ℝ)/R)^(3/2+η))^2 = ((r:ℝ)/R)^3 * ((r:ℝ)/R)^(2*η) := by
    rw [← Real.rpow_mul_natCast (by positivity), show (3/2+η)*((2:ℕ):ℝ)=3+2*η by
      push_cast; ring, Real.rpow_add (by positivity), show (3:ℝ)=((3:ℕ):ℝ) by norm_num,
      Real.rpow_natCast]
  rw [mul_pow,mul_pow,hx] at he
  refine (div_le_div_of_nonneg_right he (pow_nonneg hr'.le 3)).trans_eq ?_
  unfold unit
  field_simp

private theorem power_small (hη : 0 < η) (L : ℝ) {e : ℝ} (he : 0 < e) :
    ∃ K : ℕ, 2 ≤ K ∧ L^2 * ((K:ℝ)⁻¹)^(2*η) ≤ e := by
  have ht := (tendsto_rpow_atTop (by positivity : 0 < 2*η)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨K,hK,h⟩ := ((eventually_ge_atTop 2).and
    (ht.eventually (eventually_ge_atTop (L^2/e)))).exists
  change L^2/e ≤ (K:ℝ)^(2*η) at h
  have hk : 0 < (K:ℝ) := Nat.cast_pos.mpr (by omega)
  refine ⟨K,hK,?_⟩
  rw [Real.inv_rpow hk.le,← div_eq_mul_inv,div_le_iff₀ (by positivity),mul_comm]
  exact (div_le_iff₀ he).mp h

variable {K : ℕ}

theorem bubble_trivial (hν : Active ν) (r : ℕ) :
    (∑ x ∈ box r, twoPoint ν x ^ 2) ≤ boxSum ν r ^ 2 := by
  have h (x : Site) (hx : x ∈ box r) : twoPoint ν x ≤ boxSum ν r :=
    Finset.single_le_sum (f := twoPoint ν) (fun y _ => hν.twoPoint_nonneg y) hx
  rw [sq (boxSum _ _)]
  conv_rhs => rhs; unfold boxSum
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun x hx => ?_
  rw [sq]
  exact mul_le_mul_of_nonneg_right (h x hx) (hν.twoPoint_nonneg _)

theorem outside (hν : Active ν)
    (hr : 0 < r) (hk : 0 < K) (hc : r ≤ K*R) {x : Site} (hx : x ∉ box R) :
    twoPoint ν x ≤ pointDecayConstant * (K:ℝ)^3 * (boxSum ν r / (r:ℝ)^3) := by
  have hl : (R:ℝ) < ‖x‖ := lt_of_not_ge (fun h => hx (mem_box_norm.mpr h))
  exact Length.Ratio.Window.point_density hν hr hk
    ((show (r:ℝ) ≤ K * (R:ℝ) by exact_mod_cast hc).trans
      (mul_le_mul_of_nonneg_left hl.le (Nat.cast_nonneg K)))

theorem bubble_step (hν : Active ν)
    (hr : 0 < r) (hk : 0 < K) (hc : r ≤ K*R) (hR : R ≤ r) :
    (∑ x ∈ box r, twoPoint ν x ^ 2) ≤ (∑ x ∈ box R, twoPoint ν x ^ 2) +
      pointDecayConstant * (K:ℝ)^3 * unit ν r := by
  have hs := Cut.box_subset hR
  rw [← Finset.sum_sdiff hs (f := fun x => twoPoint ν x ^ 2),add_comm]
  refine add_le_add_right ?_ _
  let q := pointDecayConstant * (K:ℝ)^3 * (boxSum ν r / (r:ℝ)^3)
  have hp : 0 ≤ q := by
    have := pointDecayConstant_pos
    have hx : 0 < boxSum ν r := Critical.susceptibility_pos hν.regular.nonneg r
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

/-- Only the record at the outer radius is required. All inner
radii are compared to it before the annular induction is started. -/
theorem bubble_le (hη : 0 < η) (hL : 0 < L) :
    ∃ D : ℝ, 0 < D ∧ ∀ {ν : State}, Active ν → ∀ R : ℕ, 1 ≤ R →
      Charge.Regular (boxSum ν) (3/2+η) L R →
      (∑ x ∈ box R, twoPoint ν x ^ 2) ≤ D * (boxSum ν R ^ 2 / (R:ℝ)^3) := by
  obtain ⟨K,hK,hsmall⟩ := power_small hη 1 (by norm_num : (0:ℝ) < 1/2)
  rw [one_pow,one_mul] at hsmall
  let T := pointDecayConstant * ((2*K:ℕ):ℝ)^3
  let D := (K:ℝ)^3 * L^2 + 2*T*L^2
  have hT : 0 < T := by have := pointDecayConstant_pos; unfold T; positivity
  have hD : 0 < D := by unfold D; positivity
  refine ⟨D,hD,fun {ν} hν R hR hg => ?_⟩
  let V := fun t : ℕ => (t/(R:ℝ))^(2*η) * unit ν R
  have hv (t : ℕ) (ht : 1 ≤ t) (hle : t ≤ R) : unit ν t ≤ L^2 * V t := by
    rw [show L^2 * V t = L^2 * ((t:ℝ)/R)^(2*η) * unit ν R by unfold V; ring]
    exact unit_bound hν hg ht hle
  have hv' (t : ℕ) : 0 ≤ V t :=
    mul_nonneg (Real.rpow_nonneg (by positivity) _) (unit_pos hν hR).le
  have hi (t : ℕ) (ht : 1 ≤ t) (hle : t ≤ R) :
      (∑ x ∈ box t, twoPoint ν x ^ 2) ≤ D * V t := by
    induction t using Nat.strong_induction_on with
    | ind t ih =>
      by_cases h : K ≤ t
      · obtain ⟨h₁,h₂,h₃,h₄⟩ := floor_geometry hK h
        have hb := bubble_step hν ht (by omega : 0 < 2*K) h₄ h₂.le
        have hp : V (t/K) ≤ 1/2 * V t := by
          have hq : (t/K:ℕ)/(R:ℝ) ≤ (K:ℝ)⁻¹ * (t/(R:ℝ)) := by
            rw [← mul_div_assoc]
            refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg R)
            rw [le_inv_mul_iff₀ (by positivity : 0 < (K:ℝ))]
            exact_mod_cast h₃
          unfold V
          rw [← mul_assoc]
          refine mul_le_mul_of_nonneg_right ?_ (unit_pos hν hR).le
          have hi := Real.rpow_le_rpow (by positivity) hq (show 0 ≤ 2*η by positivity)
          rw [Real.mul_rpow (by positivity) (by positivity)] at hi
          exact hi.trans (mul_le_mul_of_nonneg_right hsmall (by positivity))
        have hu := ih _ h₂ h₁ (h₂.le.trans hle)
        have hu' := hu.trans
          (mul_le_mul_of_nonneg_left hp (by positivity))
        have hw := mul_le_mul_of_nonneg_left (hv t ht hle) hT.le
        refine hb.trans ((add_le_add hu' hw).trans ?_)
        have hj : T * L^2 ≤ D/2 := by unfold D; linarith only [show 0 ≤ (K:ℝ)^3*L^2 by positivity]
        linarith only [mul_le_mul_of_nonneg_right hj (hv' t)]
      have h₁ : (t:ℝ)^3 ≤ (K:ℝ)^3 :=
        pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr (by omega)) _
      have h₂ : (t:ℝ)^3*L^2 ≤ D := by
        unfold D
        linarith only [mul_le_mul_of_nonneg_right h₁ (sq_nonneg L),mul_nonneg hT.le (sq_nonneg L)]
      refine (bubble_trivial hν t).trans ?_
      exact (show boxSum ν t ^ 2 = (t:ℝ)^3 * unit ν t from
        (mul_div_cancel₀ _ (by positivity)).symm).trans_le
        ((mul_le_mul_of_nonneg_left (hv t ht hle) (by positivity : 0 ≤ (t:ℝ)^3)).trans
          (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right h₂ (hv' _)))
  simpa only [V,unit,div_self (show (R:ℝ) ≠ 0 by positivity),Real.one_rpow,one_mul] using hi R hR le_rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.White
end
