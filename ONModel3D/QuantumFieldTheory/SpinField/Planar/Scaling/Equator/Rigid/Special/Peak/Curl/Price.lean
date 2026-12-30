module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Filter.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Wall.Initial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Curvature.Scale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The initial divergence has the fourth-power wall bound throughout
the moving interval. The constant is uniform down to zero envelope rate. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter

open Filter Set Stress.Fixed Stress.Fixed.Construction
open Selection Selection.Observation.Estimate Selection.Observation.Estimate.Discrete
open Speed (spacing error exponential)
open Equator.Peak (amplitude sigma boundary)
open Equator.Peak.Wall (terminal Table Template)
open Real (exp log)

variable {V : ℝ → Raw} {T : Template (signal V)} {t₀ α κ ξ K β : ℝ}

private theorem unit_change (U : Raw) (t : ℝ) {u : ℝ} (hu : 0 < u) :
    m (u * exp t) (vector (spacing t) U) = (u^4)⁻¹ * price U (log u + t) := by
  rw [price_eq,terminal,Real.exp_add,Real.exp_log hu,mul_pow,← mul_assoc,← mul_assoc,
    inv_mul_cancel₀ (pow_pos hu 4).ne',one_mul]
  simp only [m,vector,spacing,Real.exp_neg,inv_inv,prediction_smul,
    abs_of_nonneg (pow_pos (Real.exp_pos t) 4).le,Finset.mul_sum]

private theorem envelope (h : Table V T α κ ξ t₀ K) {t r u : ℝ} (hr : 0 ≤ r) (hu : 0 < u)
    (hs : t₀ ≤ log u + t) (L R : ℝ) :
    signal V (log u + t) + error β t ≤
      amplitude (signal V) t₀ β r L R t * max (u^r) (u^(-r)) := by
  have h₁ := Speed.le_exponential hr (fun t _ => signal_nonneg V t) h.cap t hs
  rw [add_sub_cancel_right] at h₁
  have h₂ : exp (r * |log u|) ≤ max (u^r) (u^(-r)) := by
    rcases le_total 0 (log u) with hl | hl
    · rw [abs_of_nonneg hl,mul_comm,← Real.rpow_def_of_pos hu]
      exact le_max_left _ _
    · rw [abs_of_nonpos hl,mul_comm,neg_mul,← mul_neg,← Real.rpow_def_of_pos hu]
      exact le_max_right _ _
  have h₃ : 1 ≤ exp (r * |log u|) := Real.one_le_exp_iff.mpr (by positivity)
  have h₄ := mul_le_mul_of_nonneg_right h₁ (Real.exp_pos (r * |log u|)).le
  rw [mul_right_comm,← Real.exp_add,neg_mul,neg_add_cancel,Real.exp_zero,one_mul] at h₄
  have hp := Speed.exponential_nonneg hr (fun t _ => signal_nonneg V t) h.cap t
  rw [amplitude,add_mul]
  refine add_le_add (h₄.trans (mul_le_mul_of_nonneg_left h₂ hp)) ?_
  have hσ : error β t ≤ sigma β r L R t := le_add_of_nonneg_right (Real.exp_pos _).le
  exact hσ.trans (le_mul_of_one_le_right ((Speed.error_pos _ _).le.trans hσ) (h₃.trans h₂))

/-- Predict the actual vector at all logarithmic shifts of size at most the mesh window. -/
theorem vector_price (h : Table V T α κ ξ t₀ K) (hI : Change.Interval V α κ ξ) (hβ : β < ξ) :
    ∀ᶠ t : ℝ in atTop, ∀ L R r : ℝ, 0 ≤ r → ∀ u : ℝ, 0 < u → |log u| ≤ t^ξ →
      m (u * exp t) (vector (spacing t) (V t)) ≤
        amplitude (signal V) t₀ β r L R t * (u^4)⁻¹ * max (u^r) (u^(-r)) := by
  obtain ⟨ε,hε,hwindow⟩ := hI 1 one_pos
  filter_upwards [hwindow,Change.late h.unit 1,eventually_ge_atTop (2*t₀),
    eventually_ge_atTop (0:ℝ),report_power_le (reportScale_bound h.alpha h.kappa) hε h.room 1,
    Speed.error_rpow_le hβ one_pos] with t hw ht h₀ ht₀ he hsmall L R r hr u hu hu'
  have hs : t₀ ≤ log u + t := by linarith only [(abs_le.mp hu').1,ht,h₀]
  have hs' : 0 ≤ log u + t := by linarith only [(abs_le.mp hu').1,ht,ht₀]
  have h₁ := hw (log u + t) (by rw [add_sub_cancel_right,one_mul]; exact hu')
  rw [Real.rpow_one] at he hsmall
  have hc := (Change.divergence_price _ hs').trans (h₁.trans (he.trans hsmall))
  rw [unit_change _ _ hu,mul_comm _ ((u^4)⁻¹),mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (price_le (fun i j => (h.bounded t (by linarith only [ht₀,h₀]) i j).1)
    (h.bounded _ hs) _).trans ?_
  exact (add_le_add le_rfl hc).trans (envelope h hr hu hs L R)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter
