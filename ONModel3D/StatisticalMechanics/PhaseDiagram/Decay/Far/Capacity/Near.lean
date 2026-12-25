module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Trace.Near.Size
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Third.Scale
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Tensor.Kernel
import Mathlib.Tactic

/-! The part of the Newton potential near its pole. In the continuum and on the lattice
it is at most a multiple of the square of the radius, steep/capacity.md, the second input. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Capacity

open Filter MeasureTheory Set
open QuantumFieldTheory.SpinField.OrderedPhase
open Newton (Space kernel angular ballIntegral)
open Tensor (point point_apply point_sub card_box_le)

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}

theorem integrable_ball_inv (a : ℝ) :
    IntegrableOn (fun x : Space => ‖x‖⁻¹) (Metric.ball 0 a) := by
  have h1 : IntegrableOn kernel (Metric.closedBall (0 : Space) a) :=
    Newton.locallyIntegrable_kernel.integrableOn_isCompact (isCompact_closedBall _ _)
  have h2 := (h1.mono_set Metric.ball_subset_closedBall).const_mul (4 * Real.pi)
  refine h2.congr (ae_of_all _ fun x => ?_)
  have hp : (4 * Real.pi) ≠ 0 := by positivity
  simp only [kernel, mul_inv]
  field_simp

/-- The Newton potential of a small ball at its center. -/
theorem integral_ball_inv {a : ℝ} (ha : 0 < a) :
    ∫ x in Metric.ball (0 : Space) a, ‖x‖⁻¹ = 2 * Real.pi * a ^ 2 := by
  have h1 := Newton.polar_ball (fun x : Space => ‖x‖⁻¹) ha (integrable_ball_inv a)
  rw [ballIntegral] at h1
  rw [h1]
  have h2 : ∀ s ∈ uIcc 0 a, s ^ 2 * angular (fun x : Space => ‖x‖⁻¹) s = 4 * Real.pi * s := by
    intro s hs
    rw [uIcc_of_le ha.le] at hs
    have h3 : angular (fun x : Space => ‖x‖⁻¹) s = 4 * Real.pi * s⁻¹ := by
      simp only [angular, norm_smul, Newton.norm_coe, mul_one, Real.norm_eq_abs, abs_of_nonneg hs.1,
        integral_const, Newton.sphere_area, smul_eq_mul]
    rw [h3]
    rcases hs.1.eq_or_lt with h0 | h0
    · simp [← h0]
    · field_simp
  rw [intervalIntegral.integral_congr h2, intervalIntegral.integral_const_mul, integral_id]
  ring

theorem point_box {R m : ℕ} (hR : 0 < R) {a : ℝ} {x : Site} (hx : ‖point R x‖ < a)
    (hm : a * R ≤ m) : x ∈ box m := by
  have hr : (0:ℝ) < R := by exact_mod_cast hR
  refine Fintype.mem_piFinset.mpr fun k => Finset.mem_Icc.mpr (abs_le.mp ?_)
  have h1 := (Tensor.abs_apply_le (point R x) k).trans_lt hx
  rw [point_apply, abs_div, abs_of_pos hr, div_lt_iff₀ hr] at h1
  exact_mod_cast (h1.trans_le hm).le

/-- The two-point function near the origin. -/
theorem sum_charge_le (h : Threshold.BoundaryState β ν) (hN : 2 ≤ N.val) {m : ℕ} (hm : 1 ≤ m) :
    ∑ v ∈ box m, charge i j 1 ν v ≤ 187500 * (m:ℝ) ^ 2 := by
  let n := Nat.log 2 m + 1
  have h1 : m ≤ 2 ^ n := (Nat.lt_pow_succ_log_self (by norm_num) m).le
  have h2 : 2 ^ n ≤ 2 * m := by
    rw [pow_succ]
    have := Nat.pow_log_le_self 2 (by omega : m ≠ 0)
    omega
  have hsub : box m ⊆ box (2 ^ n) := fun x hx => by
    refine Fintype.mem_piFinset.mpr fun k => ?_
    have h3 := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hx k)
    have h4 : (m:ℤ) ≤ (2 ^ n : ℕ) := by exact_mod_cast h1
    exact Finset.mem_Icc.mpr ⟨by linarith [h3.1], by linarith [h3.2]⟩
  have h3 (x : Site) : charge i j 1 ν x ≤ 375 * (1 / (1 + (Radial.rad x : ℝ))) :=
    (Ratio.Trace.charge_le h hN x).trans (by
      rw [mul_one_div]
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (by linarith [Ratio.Trace.rad_le_norm x]))
  calc _ ≤ ∑ x ∈ box m, 375 * (1 / (1 + (Radial.rad x : ℝ))) := Finset.sum_le_sum fun x _ => h3 x
    _ ≤ ∑ x ∈ box (2 ^ n), 375 * (1 / (1 + (Radial.rad x : ℝ))) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun x _ _ => by positivity
    _ ≤ 375 * (125 * 4 ^ n) := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (Radial.inverse_box n) (by norm_num)
    _ ≤ _ := by
        have h4 : (4:ℝ) ^ n = (2 ^ n) ^ 2 := by rw [← pow_mul, mul_comm n 2, pow_mul]; norm_num
        have h5 : (2:ℝ) ^ n ≤ 2 * m := by exact_mod_cast h2
        rw [h4]
        nlinarith [pow_le_pow_left₀ (by positivity) h5 2]

/-- The part of a lattice potential near its pole, in the units of the radius. -/
theorem near_sum (hN : 2 ≤ N.val) (h : Threshold.BoundaryState β ν) (hij : i ≠ j)
    (hq : Combine.Quadratic ν) : ∃ C : ℝ, 0 < C ∧ ∀ a : ℝ, 0 < a → ∀ᶠ R : ℕ in atTop,
      ∀ (B : Finset Site) (z : Site),
        ∑ x ∈ B with ‖point R (z - x)‖ < a, (charge i j 1 ν (z - x) + axial i j ν R * a⁻¹) ≤
          C * a ^ 2 * ((R:ℝ) ^ 3 * axial i j ν R) := by
  classical
  obtain ⟨A, B', C', R₀, hP⟩ := exists_profile hN h hij hq
  have hA := hP.pos.1
  refine ⟨750000 / A + 216, by positivity, fun a ha => ?_⟩
  obtain ⟨R₁, hR₁⟩ := exists_nat_ge a⁻¹
  filter_upwards [eventually_ge_atTop R₁, eventually_ge_atTop 1] with R h1 h2 B z
  have hr : (1:ℝ) ≤ R := by exact_mod_cast h2
  have hr0 : (0:ℝ) < R := by linarith
  have haR : 1 ≤ a * R := by
    have h3 : a⁻¹ ≤ (R:ℝ) := hR₁.trans (by exact_mod_cast h1)
    rwa [inv_le_iff_one_le_mul₀' ha] at h3
  let m := ⌈a * R⌉₊
  have hm1 : a * R ≤ m := Nat.le_ceil _
  have hm2 : (m:ℝ) ≤ 2 * (a * R) := by
    have := (Nat.ceil_lt_add_one (by positivity : 0 ≤ a * R)).le
    exact this.trans (by linarith)
  have hm : 1 ≤ m := by exact_mod_cast (haR.trans hm1)
  have hg : A / R ≤ axial i j ν R := hP.lower R h2
  have hg0 := (Growth.profile h hij).pos R
  have hin : (B.filter fun x => ‖point R (z - x)‖ < a).image (z - ·) ⊆ box m := fun v hv => by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hv
    exact point_box h2 (Finset.mem_filter.mp hx).2 hm1
  have e1 (F : Site → ℝ) : ∑ x ∈ B with ‖point R (z - x)‖ < a, F (z - x) =
      ∑ v ∈ (B.filter fun x => ‖point R (z - x)‖ < a).image (z - ·), F v :=
    (Finset.sum_image fun x _ y _ hxy => sub_right_injective hxy).symm
  rw [e1 fun v => charge i j 1 ν v + axial i j ν R * a⁻¹]
  have hc (v : Site) := (Growth.profile h hij).charge_nonneg v
  refine (Finset.sum_le_sum_of_subset_of_nonneg hin fun v _ _ =>
    add_nonneg (hc v) (by positivity)).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  have k1 := sum_charge_le (i := i) (j := j) h hN hm
  have k2 : ((box m).card : ℝ) ≤ 27 * m ^ 3 := by
    have := card_box_le (L := 1) le_rfl hm
    simpa using this
  have k3 : (m:ℝ) ^ 2 ≤ 4 * (a ^ 2 * R ^ 2) := by
    nlinarith [pow_le_pow_left₀ (Nat.cast_nonneg m) hm2 2]
  have k4 : (m:ℝ) ^ 3 ≤ 8 * (a ^ 3 * R ^ 3) := by
    have := pow_le_pow_left₀ (Nat.cast_nonneg m) hm2 3
    nlinarith
  have k5 : (R:ℝ) ^ 2 ≤ R ^ 3 * axial i j ν R / A := by
    rw [le_div_iff₀ hA]
    have := mul_le_mul_of_nonneg_left hg (pow_pos hr0 3).le
    calc (R:ℝ) ^ 2 * A = R ^ 3 * (A / R) := by field_simp
      _ ≤ _ := this
  have k6 : ∑ v ∈ box m, charge i j 1 ν v ≤ 750000 / A * a ^ 2 * (R ^ 3 * axial i j ν R) := by
    refine k1.trans ?_
    calc 187500 * (m:ℝ) ^ 2 ≤ 187500 * (4 * (a ^ 2 * (R ^ 3 * axial i j ν R / A))) := by gcongr; nlinarith [mul_le_mul_of_nonneg_left k5 (sq_nonneg a)]
      _ = _ := by ring
  have k7 : ((box m).card : ℝ) * (axial i j ν R * a⁻¹) ≤ 216 * a ^ 2 * (R ^ 3 * axial i j ν R) := by
    calc _ ≤ 27 * (8 * (a ^ 3 * (R:ℝ) ^ 3)) * (axial i j ν R * a⁻¹) := by
          gcongr
          exact k2.trans (by gcongr)
      _ = _ := by field_simp; ring
  linarith

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Capacity
end
