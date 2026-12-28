module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Distance.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Square
import Mathlib.Tactic.Linarith

/-! Recover a central square-root moment from the spatial average
and a single long difference of sufficiently high order. At small
radii the probability bound suffices without smoothing. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Distance

open MeasureTheory StatisticalMechanics PhaseDiagram
open LayerBridge.Surface
open Angle
open NonGaussian (betaChi)
open NonGaussian.Threshold (betaChi_pos)

variable {ν μ : ProbabilityMeasure (SpinConfiguration 2)}
    {D C S : Finset Site} {β : ℝ} {σ τ : SpinConfiguration 2}
open Plan.Scale
open Smoothing (K mass w)

variable {b s n r d p : ℕ} {o : Site} {A M : ℝ}
open Smoothing (price price_one)

private theorem price_sum {u v a c C : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (h₁ : c ≤ C) (h₂ : c * a ≤ C) : c * (u + a * v) ≤ C * (v + u) := by
  linarith only [mul_le_mul_of_nonneg_right h₁ hu, mul_le_mul_of_nonneg_right h₂ hv]

theorem square_center (hν : IsFreeBoundaryState betaChi ν)
    (hβ : 2 < β) (hβ' : β < 3) (hp : 1 ≤ p) (ha : 0 < A)
    (hv : square.Averaged ν (decay β) p A)
    (hl : ∀ b : ℕ, 1 ≤ b → ∃ M : ℝ, 0 ≤ M ∧ Long ν b M) :
    ∃ B : ℝ, 1 ≤ B ∧ square.AtCenter ν p B (fun r d => ((r : ℝ) / d) ^ 2) := by
  obtain ⟨b,hb,h⟩ := Smoothing.square_inner hβ hβ' hp
  obtain ⟨M,hm,hL⟩ := hl b hb
  let T := max (max (max 16 A) (max (price b) (price b * pointFactor b)))
    (max (4 * pointFactor b) (costFactor M b))
  have h₁ : 16 ≤ T := ((le_max_left ..).trans (le_max_left ..)).trans (le_max_left ..)
  have h₂ : A ≤ T := ((le_max_right ..).trans (le_max_left ..)).trans (le_max_left ..)
  have h₃ : price b ≤ T := ((le_max_left ..).trans (le_max_right ..)).trans (le_max_left ..)
  have h₄ : price b * pointFactor b ≤ T :=
    ((le_max_right ..).trans (le_max_right ..)).trans (le_max_left ..)
  have h₅ : 4 * pointFactor b ≤ T := (le_max_left ..).trans (le_max_right ..)
  have h₆ : costFactor M b ≤ T := (le_max_right ..).trans (le_max_right ..)
  have h₇ := (price_one b).trans h₃
  obtain ⟨B,hB,hb'⟩ := h T h₇
  have hdB : B ≤ 2 * B ^ 2 := by nlinarith only [hB]
  refine ⟨2 * B ^ 2, hB.trans hdB, ?_⟩
  intro o r d hr hd
  have hrd : r ≤ d := by omega
  rcases hb' r d hr hd with hnear | ⟨s,hs,hroom,happly⟩
  · exact square.score_power hν hrd o p (near_scale (hr.trans hrd) hnear)
  refine le_trans ?_ (pow_le_pow_left₀
    (mul_nonneg (zero_le_one.trans hB) (sq_nonneg _))
    (mul_le_mul_of_nonneg_right hdB (sq_nonneg ((r : ℝ) / d))) p)
  let Y := square.score betaChi ν (move o (box d)) (move o (box r))
  let π := (Collar.localLaw o d).toMeasure
  have hY : Continuous Y := square.continuous_score _ _ _ _
  have hn : ∀ σ, 0 ≤ Y σ := square.score_nonneg _ _ _ _
  have hβ₀ := (zero_lt_two.trans hβ).le
  by_cases ht : 2 * r ≤ b * s
  · refine happly π Y (square.block ν r (move o (box d)) o (b * s))
      (detail ν r d o b s 1) hY (square.continuous_block _ _ _ _ _)
      (continuous_detail _ _ _ _ _ _ _) hn (square.block_nonneg _ _ _ _ _)
      (detail_nonneg _ _ _ _ _ _ _) (fun σ => ?_) (fun σ => ?_)
      (low_detail hL hν hm h₆ hb hs hr o hd hroom ht)
      (high_average hv hβ₀ ha.le h₂ hb hs hr o ht hroom)
    · exact (square_le hν r d o hb hs σ).trans
        (price_sum (detail_nonneg _ _ _ _ _ _ _ _) (square.block_nonneg _ _ _ _ _ _) h₃ h₄)
    exact (detail_upper hν hb hd o hs hroom σ).trans h₅
  have hshort := short_scale (r := r) hβ₀ hβ' hs
    ((Nat.le_mul_of_pos_left _ hb).trans (le_of_lt (not_le.mp ht)))
  refine happly π Y Y (fun _ => 0) hY hY continuous_const hn hn (fun _ => le_rfl)
    (fun σ => ?_) (fun _ => zero_le_one.trans h₇) ?_
    (square.score_power hν hrd o p (hshort.trans (mul_le_mul_of_nonneg_right h₁
      (by positivity))))
  · rw [add_zero]
    exact le_mul_of_one_le_left (hn σ) h₇
  rw [integral_zero]
  exact mul_nonneg (zero_le_one.trans h₇) (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Distance
end
