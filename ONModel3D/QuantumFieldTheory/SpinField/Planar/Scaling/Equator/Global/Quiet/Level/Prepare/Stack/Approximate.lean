module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Prepare.Stack.Window
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A uniform bound on a fixed compact set controls the mean square of
the associated field reading. Thus the angular sums of slab readings
converge in the ambient Hilbert space. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Stack

open Critical Filter MeasureTheory Set Real
open QFTInfra.Foundation (Point)
open Sphere (weight weight_pos smooth_weight envelope envelope_integrable)
open Rigid.Special.Axis.Margin (slabTime_shrinks)
open scoped Topology

variable {Q : FieldLaw 2} {c Δ : ℝ} (hu : Stress.UnitCovariance (Q.map fun w => c • w) Δ)
    (hΔ : Δ ∈ Ioo (0:ℝ) (3/2))

include hu hΔ

/-- Supremum norm control on tests with one common support. -/
theorem reading_bound (R : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : RealTest) (ε : ℝ), 0 ≤ ε → (∀ x, |f x| ≤ ε) →
      (∀ x, R < ‖x‖ → f x = 0) → ‖reading hu f‖ ≤ ε * C := by
  have hw : Continuous fun x => (Sphere.weight (3-Δ) x)⁻¹ :=
    (smooth_weight _).continuous.inv₀ fun x => (weight_pos _ x).ne'
  obtain ⟨K,hK⟩ := (isCompact_closedBall (0 : Point 2) R).exists_bound_of_continuousOn hw.continuousOn
  let B := ∫ x, envelope Δ x
  let L := sqrt |B| + 1
  have hL : B ≤ L^2 := by
    have h := sq_sqrt (abs_nonneg B)
    dsimp only [L]
    nlinarith only [h,le_abs_self B,sqrt_nonneg |B|]
  refine ⟨(|K|+1) * L,by unfold L; positivity,fun f ε hε hb hf => ?_⟩
  have ht (x : Point 2) : |f x| ≤ ε * (|K|+1) * Sphere.weight (3-Δ) x := by
    have hp := weight_pos (3-Δ) x
    rcases le_or_gt ‖x‖ R with hx|hx
    · have h := hK x (by rwa [Metric.mem_closedBall,dist_zero_right])
      rw [Real.norm_of_nonneg (inv_nonneg.mpr hp.le)] at h
      have hh := (inv_le_iff_one_le_mul₀ hp).mp (h.trans
        ((le_abs_self K).trans (le_add_of_nonneg_right zero_le_one)))
      rw [mul_assoc]
      exact (hb x).trans (le_mul_of_one_le_right hε hh)
    · rw [hf x hx,abs_zero]
      positivity
  have hi := dominated_integrable hΔ f.continuous.measurable ht
  have hj := (envelope_integrable hΔ).const_mul ((ε*(|K|+1))^2)
  have hE : energy Δ f ≤ (ε*(|K|+1))^2 * B := by
    refine (integral_mono hi hj fun x => (Real.le_norm_self _).trans (dominated_le hΔ.1 ht x)).trans_eq ?_
    exact integral_const_mul _ _
  refine le_of_sq_le_sq ?_ (by unfold L; positivity)
  rw [reading_sq]
  exact hE.trans ((mul_le_mul_of_nonneg_left hL (sq_nonneg _)).trans_eq (by ring))

variable {n : ℕ} {R : ℝ} {f : RealTest}

theorem Window.quad_limit (h : Window n R f) :
    Tendsto (fun p : ℕ × ℕ => quad p.2 (fun θ => reading hu (h.test p.1 θ)))
      (atTop.curry atTop) (𝓝 (reading hu f)) := by
  obtain ⟨C,hC,hb⟩ := reading_bound hu hΔ (R+1)
  refine Metric.tendsto_nhds.mpr fun ε he => eventually_curry_iff.mpr ?_
  filter_upwards [h.sumTest_close (show 0 < ε/2/C by positivity),slabTime_shrinks 1 zero_lt_one]
    with m hm hs
  filter_upwards [hm] with N hN
  rw [← h.sumTest_reading hu,dist_eq_norm,reading_sub]
  refine (hb _ (ε/2/C) (by positivity) hN (fun x hx => ?_)).trans_lt ?_
  · rw [sub_apply,h.sumTest_support hs N hx]
    have hf : f x = 0 := by
      by_contra hh
      linarith only [hx,(Collision.norm_le_radius _).trans (h.extent _ hh)]
    rw [hf,sub_zero]
  · rw [div_mul_cancel₀ _ hC.ne']
    exact half_lt_self he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Stack
