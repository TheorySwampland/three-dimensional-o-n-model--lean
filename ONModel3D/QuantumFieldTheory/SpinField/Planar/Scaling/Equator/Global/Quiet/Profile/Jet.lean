module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Cap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Barrier.Taylor.Local
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Second-order expansion in the curvature of the lattice source at a
finite radius. The coefficients are compact tests on the same ball, with
bounds that do not depend on the length. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile

open Critical NonGaussian MeasureTheory Filter Set Real
open QFTInfra.Foundation (Point radius)
open Collision (Window)
open Sphere
open Sphere.Barrier.Taylor (Local Expansion)
open scoped ContDiff

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {s t R L : ℝ} {x : Point 2}

/-- A smooth function supported in a ball as a test. -/
@[expose] noncomputable def pack (f : Point 2 → ℝ) (hf : ContDiff ℝ ∞ f)
    (h : ∀ x, 2*R < ‖x‖ → f x = 0) : RealTest :=
  HasCompactSupport.toSchwartzMap (f := f)
    (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Point 2) (2*R))
      fun x hx => by
        rw [Metric.mem_closedBall,dist_zero_right]
        exact le_of_not_gt fun hc => hx (h x hc)) hf

theorem quarter_smooth : ContDiff ℝ ∞ (fun x : Point 2 => radius x^2/4) :=
  smooth_radius.div_const 4

theorem quarter_nonneg (x : Point 2) : 0 ≤ radius x^2/4 := by positivity

private theorem front_far (hν : IsFreeBoundaryState betaChi ν) (t : ℝ) (hs : 0 ≤ s) (hR : 0 < R)
    (x : Point 2) (hx : 2*R < ‖x‖) : front hν t hs hR x = 0 :=
  front_zero hν hs hR t (hx.le.trans (Collision.norm_le_radius x))

/-- The loss of the source under curvature starts at first order. -/
theorem front_jet (hν : IsFreeBoundaryState betaChi ν) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (t : ℝ) {R : ℝ} (hR : 0 < R), 1 ≤ R → ∃ u₁ u₂ : RealTest,
      ∀ {s : ℝ} (hs : 0 ≤ s), s*R^2 ≤ 1 →
        Expansion R (C*R^6) s (front hν t le_rfl hR - front hν t hs hR) 0 u₁ u₂ := by
  obtain ⟨C,hC,h⟩ := gain_taylor hν
  have hC' := zero_lt_one.trans_le hC
  refine ⟨C,hC,fun t R hR hR₁ => ?_⟩
  obtain ⟨a,b,ha,hb,hg⟩ := h t
  let q := front hν t le_rfl hR
  have hq (x : Point 2) : q x ∈ Icc (0:ℝ) 1 := by
    refine ⟨(front_window hν le_rfl hR t).2 x,(front_le hν le_rfl hR t x).trans_eq ?_⟩
    rw [chord,zero_mul,zero_div,add_zero,gain_one]
  have hzero (x : Point 2) (hx : 2*R < ‖x‖) : q x = 0 := front_far hν t le_rfl hR x hx
  have hsize (x : Point 2) (hx : q x ≠ 0) : radius x^2/4 ≤ R^2 := by
    have hr : radius x < 2*R := lt_of_not_ge fun he => hx (front_zero hν le_rfl hR t he)
    have h₂ := pow_le_pow_left₀ (show 0 ≤ radius x from sqrt_nonneg _) hr.le 2
    linarith only [h₂,show (2*R)^2 = 4*R^2 by ring]
  have hqs : ContDiff ℝ ∞ q := q.smooth ⊤
  have hp (k : ℕ) (hk : k ≤ 6) : R^k ≤ R^6 := pow_le_pow_right₀ hR₁ hk
  let u₁ := pack (R := R) (fun x => -a*(radius x^2/4)^1*q x)
    ((contDiff_const.mul (quarter_smooth.pow 1)).mul hqs) fun x hx => by rw [hzero x hx,mul_zero]
  let u₂ := pack (R := R) (fun x => -b*(radius x^2/4)^2*q x)
    ((contDiff_const.mul (quarter_smooth.pow 2)).mul hqs) fun x hx => by rw [hzero x hx,mul_zero]
  have term (c : ℝ) (hc : |c| ≤ C) (k : ℕ) (hk : k ≤ 3) (x : Point 2) :
      |-c*(radius x^2/4)^k*q x| ≤ C*R^6 := by
    by_cases hx : q x = 0
    · rw [hx,mul_zero,abs_zero]
      positivity
    · have h₁ : (radius x^2/4)^k ≤ R^6 := (pow_le_pow_left₀ (quarter_nonneg x) (hsize x hx) k).trans
        (by rw [← pow_mul]; exact hp _ (by omega))
      rw [abs_mul,abs_mul,abs_neg,abs_of_nonneg (pow_nonneg (quarter_nonneg x) k),
        abs_of_nonneg (hq x).1]
      exact (mul_le_of_le_one_right (by positivity) (hq x).2).trans
        (mul_le_mul hc h₁ (pow_nonneg (quarter_nonneg x) k) hC'.le)
  refine ⟨u₁,u₂,fun {s} hs hsR => ⟨Local.zero R (by positivity),
    ⟨fun x hx => ?_,term a ha 1 (by decide)⟩,⟨fun x hx => ?_,term b hb 2 (by decide)⟩,
    ⟨fun x hx => ?_,fun x => ?_⟩⟩⟩
  · change -a*(radius x^2/4)^1*q x = 0
    rw [hzero x hx,mul_zero]
  · change -b*(radius x^2/4)^2*q x = 0
    rw [hzero x hx,mul_zero]
  · change q x - front hν t hs hR x - 0 - s*(-a*(radius x^2/4)^1*q x) -
      s^2*(-b*(radius x^2/4)^2*q x) = 0
    rw [hzero x hx,front_far hν t hs hR x hx]
    ring
  · change |q x - front hν t hs hR x - 0 - s*(-a*(radius x^2/4)^1*q x) -
      s^2*(-b*(radius x^2/4)^2*q x)| ≤ _
    have hf : front hν t hs hR x = gain ν t (1+s*(radius x^2/4)) * q x := by
      change _ = _ * front hν t le_rfl hR x
      rw [front_apply,front_apply,chord,chord,zero_mul,zero_div,add_zero,gain_one,one_mul,mul_div_assoc]
    rw [hf]
    by_cases hx : q x = 0
    · rw [hx]
      simp only [mul_zero,sub_zero,abs_zero]
      positivity
    · have hr := hsize x hx
      have hy : s*(radius x^2/4) ∈ Icc (0:ℝ) 1 := ⟨mul_nonneg hs (quarter_nonneg x),
        (mul_le_mul_of_nonneg_left hr hs).trans hsR⟩
      rw [show q x - gain ν t (1+s*(radius x^2/4)) * q x - 0 - s*(-a*(radius x^2/4)^1*q x) -
          s^2*(-b*(radius x^2/4)^2*q x) = -(gain ν t (1+s*(radius x^2/4)) -
          (1+a*(s*(radius x^2/4))+b*(s*(radius x^2/4))^2)) * q x by ring,
        abs_mul,abs_neg,abs_of_nonneg (hq x).1]
      refine (mul_le_of_le_one_right (abs_nonneg _) (hq x).2).trans ((hg _ hy).trans ?_)
      calc
        _ = C*(radius x^2/4)^3*s^3 := by ring
        _ ≤ C*(R^2)^3*s^3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (quarter_nonneg x) hr 3) hC'.le) (by positivity)
        _ = _ := by ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile
