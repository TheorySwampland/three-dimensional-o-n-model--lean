module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Hard.Control.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Subdivision.Index
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Sum the b cubed descendants at their actual normalized scale.
No step of the argument uses cancellation between different children. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Hard.Control

open Filter
open Atlas (Cell)
open scoped Classical Topology

variable {n b : ℕ} {L D P ξ α δ Δ d ε : ℝ}

theorem ratio (h : Small L D P ξ) (u : Rate b L Δ d δ) :
    L*((b:ℝ)^(δ-d)*P + (b:ℝ)^(δ-Δ)*(ξ*P+D)) ≤ P := by
  have hL := zero_le_one.trans h.one
  have hP := h.positive
  have hξ := h.loss
  have hD := h.nonneg
  have ht : 1 ≤ (b:ℝ) := by exact_mod_cast u.large.le
  have he := Real.rpow_le_rpow_of_exponent_le ht (show δ-d ≤ 1-d by linarith only [u.upper])
  refine le_trans (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_right he hP) (mul_le_mul_of_nonneg_right u.nearby
      (by positivity : 0 ≤ ξ*P+D))) hL) ?_
  linarith only [mul_le_mul_of_nonneg_right u.suppress hP,
    mul_le_mul_of_nonneg_right h.margin hP,h.source]

def allowance (L D P ξ : ℝ) (b n : ℕ) (Δ d δ ε : ℝ) :=
  L * ((b:ℝ)^(-d) * (P*ε*scale (n*b) δ) +
    (b:ℝ)^(-Δ) * (ξ*(P*ε*scale (n*b) δ) + D*ε*scale (n*b) δ))

theorem aggregate (h : Small L D P ξ) (u : Rate b L Δ d δ) (hn : 0 < n) (he : 0 ≤ ε) :
    (b:ℝ)^3 * allowance L D P ξ b n Δ d δ ε ≤ P*ε*scale n δ := by
  have hb := zero_lt_one.trans u.large
  calc
    _ = L * (((b:ℝ)^3 * (b:ℝ)^(-d) * scale (n*b) δ) * P +
          ((b:ℝ)^3 * (b:ℝ)^(-Δ) * scale (n*b) δ) * (ξ*P+D)) * ε := by
      unfold allowance
      ring
    _ = (L*((b:ℝ)^(δ-d)*P + (b:ℝ)^(δ-Δ)*(ξ*P+D)))*ε*scale n δ := by
      rw [scale_ratio hn hb,scale_ratio hn hb]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (ratio h u) he) (scale_pos hn _).le

theorem children {E : Type} [NormedAddCommGroup E] (h : Small L D P ξ)
    (u : Rate b L Δ d δ) (hn : 0 < n) (he : 0 ≤ ε) (g : Cell.Digit b → E)
    (hg : ∀ i, ‖g i‖ ≤ allowance L D P ξ b n Δ d δ ε) :
    ‖∑ i, g i‖ ≤ P*ε*scale n δ := by
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => hg i).trans ?_)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,
    Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow]
  exact aggregate h u hn he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Hard.Control
end
