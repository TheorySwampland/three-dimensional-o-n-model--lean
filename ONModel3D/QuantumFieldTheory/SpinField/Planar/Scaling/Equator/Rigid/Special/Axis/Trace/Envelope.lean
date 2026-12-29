module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Trace.Grid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Trace.Sample
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer.Plane
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Profile
import Mathlib.Tactic.Linarith

/-! Rounding a compact test enlarges its support by at most one.
The transverse majorant is common to all four choices of pinning. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Trace

open Critical Collision Filter MeasureTheory NonGaussian QFTInfra.Foundation
open Margin (pinPoint pinTime)
open Reading (event)
open scoped Topology

theorem separation (b c : Bool) (x y : Point 2) :
    ‖(event x).2 - (event y).2‖ ≤ 2 * ‖pinPoint b x - pinPoint c y‖ :=
  (Transfer.norm_sub_le_event_radius (pinTime b (event x).1) (pinTime c (event y).1)
    (event x).2 (event y).2).trans (Collision.Ring.radius_le_two_norm _)

private theorem compact_estimate (f : RealTest) (hf : HasCompactSupport ⇑f) :
    ∃ (K : Set (Point 2)) (C : ℝ), IsCompact K ∧ 0 < C ∧
      ∀ (a : Spacing), a.val ≤ 1 → ∀ x, f (rounded a x) ≠ 0 →
        x ∈ K ∧ |f (rounded a x)| ≤ C := by
  obtain ⟨R,hR⟩ := hf.isCompact.exists_bound_of_continuousOn continuousOn_id
  obtain ⟨C,hC⟩ := hf.isCompact.exists_bound_of_continuousOn f.continuous.continuousOn
  refine ⟨Metric.closedBall 0 (1+R),max 1 C,isCompact_closedBall _ _,
    one_pos.trans_le (le_max_left _ _),?_⟩
  intro a ha x hx
  have hs := subset_tsupport f hx
  constructor
  · apply Metric.mem_closedBall.mpr
    refine (dist_triangle x (rounded a x) 0).trans (add_le_add ?_ ?_)
    · rw [dist_comm]
      exact (rounded_dist a x).trans ha
    · rw [dist_zero_right]
      exact hR _ hs
  · rw [← Real.norm_eq_abs]
    exact (hC _ hs).trans (le_max_right _ _)

variable {ν : State} {S : LatticeFamily} {p : RealTest} {Q : FieldLaw 2} {a : ℕ → Spacing}

theorem envelope (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (ha : Vanishing a)
    (hl : Tendsto (fun j => law ν S (probeUnit ν S p) (a j)) atTop (𝓝 Q))
    {f g : RealTest} (hf : HasCompactSupport ⇑f) (hg : HasCompactSupport ⇑g) :
    ∃ (K : Set (Point 2 × Point 2)) (C : ℝ), IsCompact K ∧ 0 < C ∧
      ∀ᶠ j in atTop, ∀ (b c : Bool) (u : Point 2 × Point 2),
        (event u.1).2 ≠ (event u.2).2 →
        ‖grid ν (probeUnit ν S p) (a j) (pinPoint b u.1) (pinPoint c u.2) *
          f (rounded (a j) u.1) * g (rounded (a j) u.2)‖ ≤
        K.indicator (fun v => C * (1 + ‖(event v.1).2 - (event v.2).2‖ ^ (-(3/2:ℝ)))) u := by
  obtain ⟨A,B,hA,hB,hf'⟩ := compact_estimate f hf
  obtain ⟨D,E,hD,hE,hg'⟩ := compact_estimate g hg
  obtain ⟨C,hC,h⟩ := transverse_grid hν hS hp ha hl
  refine ⟨A ×ˢ D,C * B * E,hA.prod hD,by positivity,?_⟩
  filter_upwards [h,ha.eventually_le_const zero_lt_one] with j hj hsmall b c u hu
  by_cases hu₀ : f (rounded (a j) u.1) = 0 ∨ g (rounded (a j) u.2) = 0
  · have hz : ∀ v : Point 2 × Point 2, 0 ≤ C*B*E *
        (1 + ‖(event v.1).2 - (event v.2).2‖ ^ (-(3/2:ℝ))) := fun _ => by positivity
    rcases hu₀ with hz₁ | hz₂
    · rw [hz₁,mul_zero,zero_mul,norm_zero]
      exact Set.indicator_nonneg (fun x _ => hz x) _
    · rw [hz₂,mul_zero,norm_zero]
      exact Set.indicator_nonneg (fun x _ => hz x) _
  obtain ⟨ha',hb⟩ := hf' _ hsmall _ (not_or.mp hu₀).1
  obtain ⟨hd,he⟩ := hg' _ hsmall _ (not_or.mp hu₀).2
  have hgrid := hj _ _ _ (norm_sub_pos_iff.mpr hu) (separation b c u.1 u.2)
  rw [Set.indicator_of_mem (show u ∈ A ×ˢ D from ⟨ha',hd⟩),Real.norm_eq_abs,abs_mul,abs_mul]
  refine (mul_le_mul (mul_le_mul hgrid hb (abs_nonneg _) (by positivity)) he
    (abs_nonneg _) (by positivity)).trans_eq ?_
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Trace
