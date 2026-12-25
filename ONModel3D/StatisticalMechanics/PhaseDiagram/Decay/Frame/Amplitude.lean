module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Frame.Step
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Flat.Newton
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Flat.Growth
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Growth.Axis
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Far.Input
import Mathlib.Tactic.Linarith

/-! The output P1. Under quadratic growth of the susceptibility the ordinary
two-point function has the infrared asymptotics `a / |x|` with one positive
amplitude in all directions, plateau/drift.md, 全部充分大的半径可用. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Frame

open Filter MeasureTheory QFTInfra.Foundation
open QuantumFieldTheory.SpinField QuantumFieldTheory.SpinField.Critical
open QuantumFieldTheory.SpinField.OrderedPhase (newtonPair)
open QuantumFieldTheory.SpinField.NonGaussian.Charge.Tail (radius radius_le)
open Combine (Quadratic)
open Flat (mesh factor reading)
open Tensor (point IsNewtonian)
open scoped Topology

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)} {i j : Fin N}

/-- The amplitude along the dyadic radii of the first axis. -/
theorem dyadic_amplitude (hN : 2 ≤ N.val) (h : Threshold.BoundaryState β ν) (hq : Quadratic ν) :
    ∃ A : ℝ, 0 < A ∧ Tendsto (fun n : ℕ =>
      ((2 ^ n : ℕ) : ℝ) * spinTwoPoint ν (axis (2 ^ n))) atTop (𝓝 A) := by
  obtain ⟨hi, h₀, hX⟩ := Flat.boundary_input hN h
  have hg := hi.positive.twoPoint_nonneg
  obtain ⟨A, hA, hp, ht⟩ := exists_coefficient hN h hq
  have hs := loss_step_tendsto hN h hq
  have hNp : (0 : ℝ) < N := by exact_mod_cast N.pos
  have he : (Pi.single 0 1 : Point 2) ≠ 0 := by simp
  have hv : 0 < Flat.newtonValue (Pi.single 0 1) := by
    have := Real.pi_pos
    simp [Flat.newtonValue, Pi.single_apply]
    positivity
  refine ⟨N * (A * Flat.newtonValue (Pi.single 0 1)), by positivity,
    tendsto_of_subseq_tendsto fun ns hns => ?_⟩
  obtain ⟨φ, -, hφ⟩ := strictMono_subseq_of_tendsto_atTop hns
  obtain ⟨k, μ, S, hk, hl, hm, ho, hd⟩ := Flat.exists_limit hi hφ
  let l (n : ℕ) : ℕ := ns (φ (k n))
  have hlm : StrictMono l := hφ.comp hk
  obtain ⟨-, c, hc, hn⟩ := Flat.flat_limit hi h₀ hX hlm (hs.comp hlm.tendsto_atTop) hl hm ho hd
  have h₁ := Flat.point_limit hi hlm.tendsto_atTop hl hn he (x := fun n => axis (2 ^ l n))
    (by simp only [Flat.latticePoint_axis]; exact tendsto_const_nhds)
  have h₂ : Tendsto (fun n => reading hg plateau (l n)) atTop (𝓝 (c * newtonPair plateau plateau)) := by
    have h₃ := (isLatticeField (N := N) (varianceUnit ν hg)).power_tendsto hl
      (componentTest 0 plateau) 2
    have h₄ := hn (EuclideanSpace.single 0 1) plateau plateau plateauBump.hasCompactSupport
      plateauBump.hasCompactSupport
    rw [show ‖(EuclideanSpace.single 0 1 : SpinSpace N)‖ = 1 by simp, one_pow, one_mul] at h₄
    rw [← h₄]
    exact h₃.trans_eq (congrArg 𝓝 (integral_congr_ae (.of_forall fun ω => sq _)))
  have h₃ : Tendsto (fun n => factor hg (l n) ^ 2) atTop (𝓝 (c / A)) := by
    have h₄ := h₂.div ((ht plateau).comp hlm.tendsto_atTop) (mul_pos hA hp).ne'
    rw [mul_div_mul_right _ _ hp.ne'] at h₄
    refine h₄.congr fun n => ?_
    have h₅ := Flat.reading_pos hi (l n)
    simp only [Pi.div_apply, Function.comp_apply]
    rw [reading_eq] at h₅ ⊢
    exact mul_div_cancel_right₀ _ (pos_of_mul_pos_right h₅ (sq_nonneg _)).ne'
  refine ⟨φ ∘ k, (h₁.div h₃ (div_pos hc hA).ne').congr (fun n => ?_) |>.trans_eq ?_⟩
  · simp only [Pi.div_apply, Function.comp_apply]
    rw [factor_sq, Flat.density]
    have h₅ := (susceptibility_pos hg (2 ^ l n)).ne'
    have h₆ : (((2 ^ l n : ℕ) : ℝ)) ≠ 0 := by positivity
    field_simp
    exact mul_comm _ _
  · congr 1
    field_simp

theorem point_scale {R : ℕ} (hR : 0 < R) (x : Site) : ‖point 1 x‖ = R * ‖point R x‖ := by
  have hR' : (0 : ℝ) < R := Nat.cast_pos.mpr hR
  have h : point 1 x = (R : ℝ) • point R x := by
    ext k
    simp only [point, PiLp.smul_apply, smul_eq_mul, Nat.cast_one, div_one]
    field_simp
  rw [h, norm_smul, Real.norm_of_nonneg hR'.le]

theorem point_axis (R : ℕ) : ‖point 1 (axis R)‖ = R := by
  have h : point 1 (axis R) = EuclideanSpace.single 0 (R : ℝ) := by
    ext k
    by_cases hk : k = 0
    · subst hk
      simp [point, axis]
    · simp [point, axis, hk]
  rw [h]
  simp

theorem dyadic_newtonian (hN : 2 ≤ N.val) (h : Threshold.BoundaryState β ν) (hq : Quadratic ν) :
    IsNewtonian i j ν fun n => 2 ^ n :=
  Flat.newtonian_of_flat hN h strictMono_id (loss_step_tendsto hN h hq)

/-- P1, uniformly in the direction. -/
theorem amplitude_limit (hN : 2 ≤ N.val) (h : Threshold.BoundaryState β ν) (hij : i ≠ j)
    (hq : Quadratic ν) :
    ∃ A : ℝ, 0 < A ∧ Tendsto (fun x : Site => ‖point 1 x‖ * charge i j 1 ν x) cofinite (𝓝 A) := by
  obtain ⟨A, hA, ht⟩ := dyadic_amplitude hN h hq
  have hNp : (0 : ℝ) < N := by exact_mod_cast N.pos
  refine ⟨2 / N * A, by positivity, ?_⟩
  let m (x : Site) : ℕ := Nat.log 2 (radius x)
  have hm : Tendsto m cofinite atTop := by
    refine tendsto_atTop.mpr fun b => ?_
    refine Set.Finite.subset (box (2 ^ b)).finite_toSet fun x hx => ?_
    by_contra hn
    refine hx (Nat.le_log_of_pow_le one_lt_two ?_)
    exact (not_le.mp fun hle => hn (radius_le.mp hle)).le
  have h₁ : Tendsto (fun x => ((2 ^ m x : ℕ) : ℝ) * axial i j ν (2 ^ m x)) cofinite
      (𝓝 (2 / N * A)) := by
    refine ((ht.comp hm).const_mul (2 / (N : ℝ))).congr fun x => ?_
    rw [axial, Growth.charge_one h.stationary h.isotropic, Function.comp_apply]
    ring
  have h₂ : Tendsto (fun x => ‖point (2 ^ m x) x‖ * (charge i j 1 ν x / axial i j ν (2 ^ m x)))
      cofinite (𝓝 1) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    filter_upwards [hm.eventually (dyadic_newtonian (i := i) (j := j) hN h hq 1 4 (ε / 8) one_pos
      (by positivity)), hm.eventually_ge_atTop 1] with x hx hx₁
    have hr : radius x ≠ 0 := fun h0 => by simp [m, h0] at hx₁
    have h₃ : ((2 ^ m x : ℕ) : ℝ) ≤ radius x := by exact_mod_cast Nat.pow_log_le_self 2 hr
    have h₄ : (radius x : ℝ) ≤ 2 * ((2 ^ m x : ℕ) : ℝ) := by
      have : radius x < 2 ^ (m x + 1) := Nat.lt_pow_succ_log_self one_lt_two (radius x)
      rw [pow_succ] at this
      exact_mod_cast (by omega : radius x ≤ 2 * 2 ^ m x)
    have h₅ : (0 : ℝ) < ((2 ^ m x : ℕ) : ℝ) := by positivity
    obtain ⟨h₆, h₇⟩ := Flat.norm_point_bounds (R := 2 ^ m x) (by positivity) x
    rw [dist_zero_right, ← Growth.radius_cast] at h₆ h₇
    have h₈ : 1 ≤ ‖point (2 ^ m x) x‖ := ((one_le_div₀ h₅).mpr h₃).trans h₆
    have h₉ : ‖point (2 ^ m x) x‖ ≤ 4 := by
      have := (div_le_iff₀ h₅).mpr h₄
      linarith
    have h₁₀ := hx x h₈ h₉
    have hp : 0 < ‖point (2 ^ m x) x‖ := one_pos.trans_le h₈
    rw [Real.dist_eq, show ‖point (2 ^ m x) x‖ * (charge i j 1 ν x / axial i j ν (2 ^ m x)) - 1 =
      ‖point (2 ^ m x) x‖ * (charge i j 1 ν x / axial i j ν (2 ^ m x) - ‖point (2 ^ m x) x‖⁻¹) by
        rw [mul_sub, mul_inv_cancel₀ hp.ne'], abs_mul, abs_of_pos hp]
    exact (mul_le_mul h₉ h₁₀ (abs_nonneg _) (by norm_num)).trans_lt (by linarith)
  have h₃ := h₁.mul h₂
  rw [mul_one] at h₃
  refine h₃.congr fun x => ?_
  have h₄ := (Growth.axial_pos h hij (2 ^ m x)).ne'
  rw [point_scale (R := 2 ^ m x) (by positivity)]
  field_simp

/-- The infrared amplitude along all radii of the first axis. -/
theorem amplitude (hN : 2 ≤ N.val) (h : Threshold.BoundaryState β ν) (hij : i ≠ j)
    (hq : Quadratic ν) : Ratio.Far.Amplitude i j ν := by
  obtain ⟨A, hA, ht⟩ := amplitude_limit hN h hij hq
  have ha : Function.Injective axis := fun r s hrs => by
    rw [← Growth.radius_axis r, hrs, Growth.radius_axis]
  have hc : Tendsto axis atTop cofinite := Nat.cofinite_eq_atTop ▸ ha.tendsto_cofinite
  refine ⟨A, hA, (ht.comp hc).congr fun R => ?_⟩
  rw [Function.comp_apply, point_axis]
  rfl

/-- The Newton limit along all radii. -/
theorem newtonian (hN : 2 ≤ N.val) (h : Threshold.BoundaryState β ν) (hij : i ≠ j)
    (hq : Quadratic ν) : Ratio.Far.Newtonian i j ν := by
  obtain ⟨A, hA, ht⟩ := amplitude_limit hN h hij hq
  have ha : Function.Injective axis := fun r s hrs => by
    rw [← Growth.radius_axis r, hrs, Growth.radius_axis]
  have hc : Tendsto axis atTop cofinite := Nat.cofinite_eq_atTop ▸ ha.tendsto_cofinite
  intro a b ε ha hε
  let F (x : Site) : ℝ := ‖point 1 x‖ * charge i j 1 ν x
  let δ := min (A / 2) (A * a * ε / 4)
  have hδ : 0 < δ := by positivity
  have h₁ : ∀ᶠ x in cofinite, |F x - A| < δ := Metric.tendsto_nhds.mp ht δ hδ
  obtain ⟨K, hK⟩ := (Set.Finite.image (fun x => ‖point 1 x‖) (eventually_cofinite.mp h₁)).bddAbove
  filter_upwards [hc.eventually h₁, eventually_gt_atTop 0,
    ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const ha).eventually_gt_atTop K]
    with R hR hR₀ hR₁ x hx _
  have hR' : (0 : ℝ) < R := Nat.cast_pos.mpr hR₀
  have hp : 0 < ‖point R x‖ := ha.trans_le hx
  have h₂ : |F x - A| < δ := by
    by_contra hn
    have h₃ := hK (Set.mem_image_of_mem _ hn)
    simp only [point_scale hR₀] at h₃
    have := mul_le_mul_of_nonneg_left hx hR'.le
    linarith
  have h₃ : F (axis R) = R * axial i j ν R := by
    simp only [F, point_axis]
    rfl
  have h₄ : F x = R * ‖point R x‖ * charge i j 1 ν x := by simp only [F, point_scale hR₀]
  have hδ₁ : δ ≤ A / 2 := min_le_left _ _
  have hδ₂ : δ ≤ A * a * ε / 4 := min_le_right _ _
  have h₅ : A / 2 < F (axis R) := by linarith [(abs_lt.mp hR).1]
  have h₆ : 0 < F (axis R) := (half_pos hA).trans h₅
  have h₇ := Growth.axial_pos h hij R
  have h₈ : charge i j 1 ν x / axial i j ν R - ‖point R x‖⁻¹ =
      (F x - F (axis R)) / (F (axis R) * ‖point R x‖) := by
    rw [h₃, h₄]
    field_simp
  rw [h₈, abs_div, abs_of_pos (mul_pos h₆ hp), div_le_iff₀ (mul_pos h₆ hp)]
  have h₉ : |F x - F (axis R)| ≤ 2 * δ := by
    rw [abs_lt] at h₂ hR
    exact abs_le.mpr ⟨by linarith [h₂.1, hR.2], by linarith [h₂.2, hR.1]⟩
  calc
    _ ≤ 2 * (A * a * ε / 4) := h₉.trans (by linarith)
    _ = ε * (A / 2 * a) := by ring
    _ ≤ _ := by gcongr

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Frame
