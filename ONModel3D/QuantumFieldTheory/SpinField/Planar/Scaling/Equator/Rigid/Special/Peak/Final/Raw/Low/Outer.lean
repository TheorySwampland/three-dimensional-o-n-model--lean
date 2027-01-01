module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Raw.Low.Far
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Summable bound for every outer ring at either curvature,
including the normalization by curvature. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw.Low

open Filter MeasureTheory Real Set Metric
open QFTInfra.Foundation (Point)
open Source.Motion
open Raw.Radial (Data)
open scoped Topology

variable {d : Data} {u R ℓ : ℝ} {x v : Point 2}


variable {s τ Y Z k a H D C J K ε A A' : ℝ} {m : ℕ}
open Raw.Radial (Variables speed length amount reserve budget)
open Raw.Radial.Data (rate decay)

variable {q r L W : ℝ}

def Outer (C K D : ℝ) (m : ℕ) :=
  ∀ {s ℓ k : ℝ}, Index s ℓ k → (k+1)*order C+k ≤ (m:ℝ) →
    ∀ {d : Data} {ε a R : ℝ}, Remote d C K ε a R ℓ m →
      s/2 ≤ d.s → d.s ≤ s →
      |d.band R/d.s| ≤ D*a^2*s^(3/4:ℝ)*tail R

theorem outer (hc : 1 ≤ C) (hk : 1 ≤ K) (m : ℕ) : ∃ D > (0:ℝ), Outer C K D m := by
  obtain ⟨U,hU,ht⟩ := outer_estimate
  obtain ⟨V,hV,hv⟩ := distant_estimate
  let D := max (U*feeTotal C K*multiplier C m) (V*feeRate C K)
  have ha := feeTotal_pos hc hk
  have hb := feeRate_pos hc hk
  have hg := multiplier_pos C m
  refine ⟨D,lt_of_lt_of_le (by positivity) (le_max_left ..),?_⟩
  intro s ℓ k h hm d ε a R e hl hu
  have hr : 1 ≤ R := by linarith only [e.radius]
  have ht' := tail_pos (zero_lt_one.trans_le hr)
  have hs := h.curve
  have he := e.valid.curve
  rw [abs_div,abs_of_pos he]
  rcases le_total R (ceiling ℓ k ^ priority C) with h₁|h₂
  · have hi := mul_le_mul_of_nonneg_left (h.screened hl hu hc hr h₁ hm)
      (by positivity : 0 ≤ U*feeTotal C K*multiplier C m*a^2)
    refine (div_le_div_of_nonneg_right (ht e) he.le).trans ?_
    rw [mul_div_assoc]
    refine hi.trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left ..) (sq_nonneg a))
        (by positivity)) ht'.le
  have hi := mul_le_mul_of_nonneg_left (h.distant hl hu hc hr h₂)
    (by positivity : 0 ≤ V*feeRate C K*a^2)
  refine (div_le_div_of_nonneg_right (hv e) he.le).trans ?_
  rw [mul_div_assoc]
  refine hi.trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_right ..) (sq_nonneg a))
      (by positivity)) ht'.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw.Low
end
