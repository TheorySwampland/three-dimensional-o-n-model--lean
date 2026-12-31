module

public import ONModel3D.StatisticalMechanics.Cylinder.Conditional.Product
public import ONModel3D.StatisticalMechanics.Cylinder.Conditional.Size
public import ONModel3D.StatisticalMechanics.Cylinder.Conditional.Torque
import Mathlib.Tactic

/-! Entrywise fourth moments for the derivative of the conditional
load. In the product rule the two-covariance term charges a second
support at the already fixed site j. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Conditional

open Finset MeasureTheory
open Sign (axis action)

variable {T : Type} [AddCommGroup T] [Fintype T] [DecidableEq T]
  {N : ℕ+} {β h K : ℝ} {p : Site →+ T} {a : T → T → ℝ}
  {μ : Measure (T → Spin N)} [IsProbabilityMeasure μ]

theorem Budget.bound_factor (ha : Budget μ (action β p h) K a) (hb : 0 ≤ β)
    (hh : |h| ≤ 1) (c : Fin N) (i j : T) :
    Bound μ (fun σ => cov (action β p h) σ (bit j) (score β p h c i σ) * derivative β p h c σ j)
      ((8 * scale β + 8 * scale β ^ 2 * (49*K)) * Conditional.wide p a i j) := by
  let H := action (N := N) β p h
  have hs := scale_nonneg hb
  have hi := score_reading hb hh p c i
  have hj := score_reading hb hh p c j
  have hbit := bit_reading N p j
  have h₁ := (ha.bound_cov hb hbit hi zero_le_one hs).mul
    (continuous_mean (H := H) Sign.continuous_action (continuous_drift c j))
    (by norm_num : (0:ℝ) ≤ 4) (fun σ => mean_abs H σ (drift_le c j σ))
  have h₂ := ha.bound_pair hb hbit hi hj zero_le_one hs hs
  simp_rw [mul_comm (mean H _ (drift c j _))] at h₁
  unfold derivative
  simp_rw [mul_add]
  refine (h₁.add h₂).mono ?_
  rw [ha.rect_comm (near p j) (near p i)]
  have hr := ha.rect_nonneg (near p i) (near p j)
  exact (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left (ha.pop_near j)
    (by positivity))).trans_eq (by unfold Conditional.wide; ring)

def entryCost (β K : ℝ) (p : Site →+ T) (a : T → T → ℝ) (i j : T) :=
  (16 * scale β + 8 * scale β ^ 2 * (49*K)) * wide p a i j +
    4 * diag i j + (4 + 8 * scale β * (49*K)) / Fintype.card T +
    4 * (diag i j * scale β + edge β p i j) * (49*K) +
    6 * (scale β * scale β) * through (wide p a) i j

theorem Budget.bound_entry (ha : Budget μ (action β p h) K a) (hb : 0 ≤ β)
    (hh : |h| ≤ 1) (c : Fin N) (i j : T) :
    Bound μ (fun σ => D β p h c σ i j) (entryCost β K p a i j) := by
  have hs := scale_nonneg hb
  have h₁ := (bound_dDrift μ β p h c i j).add (ha.bound_drift hb hh c i j)
  have h₂ := (ha.bound_drift hb hh c j i).add (ha.bound_dScore hb hh c i j)
  have h₃ := ha.bound_mixed hb (score_reading hb hh p c i) (score_reading hb hh p c j) hs hs
  simp_rw [third_comm _ _ _ (score β p h c i _) (score β p h c j _)] at h₃
  have h₄ := (h₁.add (h₂.add h₃)).mul
    (continuous_mean (H := action β p h) (G := fun _ => bit j) Sign.continuous_action
      (fun _ => continuous_const)) zero_le_one
    (fun σ => mean_abs _ σ (X := bit j) fun ε => (bit_abs j ε).le)
  refine ((ha.bound_factor hb hh c i j).add h₄).mono (le_of_eq ?_)
  rw [(ha.wide p).symm j i,edge_symm β p j i]
  unfold entryCost
  ring

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Conditional
end
