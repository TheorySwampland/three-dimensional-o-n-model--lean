module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Saving.Reverse.Mean

/-! At a fixed positive fraction of the outer clock, the mark
denominators cancel their own volume factors. The remaining constant
does not depend on the radius of the initial prefixes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Saving.Reverse

open NonGaussian Bridge StatisticalMechanics.PhaseDiagram Scaling.Record
open NonGaussian.Threshold (axial)
open NonGaussian.Qualification (amplitude)
open Current.Twist.Row.Aperture.Saving (Cell ball backward separated mean)
open Current.Twist.Row.Aperture.Saving.Reverse
open scoped ENNReal

variable {β : Length.Band}
local notation "ν" => XY.freeState β
local notation "G" N => Clock.graph β N

variable {N j r : ℕ} {x y u v : Cell N} {L t S C : ℝ}
variable {V : Contact.Annulus} {E D τ : ℝ}

def constant (D C E τ : ℝ) := 2*D^2 + 16*27*C*E / τ + 2*27^2*C*E / τ^2

theorem constant_pos (hD : 0 < D) (hC : 0 < C) (hE : 0 < E) (ht : 0 < τ) :
    0 < constant D C E τ := by unfold constant; positivity

private theorem cancel (b : ℝ) {z : ℝ} (hz : 0 < z) (ht : 0 < τ) :
    2 * (D^2 * b^2) + (4 * (τ*z)⁻¹ * (2 * (2 * (27*C * z * b^2 * E))) +
      2 * ((τ*z)^2)⁻¹ * (27^2*C * z^2 * b^2 * E)) =
    constant D C E τ * b^2 := by
  unfold constant
  field_simp
  ring

theorem weighted (hm : 20 ≤ V.a * 2^V.L) (hj : V.L ≤ j) (hD : 0 < D) (hC : 0 < C)
    (ht : 0 < τ) (hs : S ≤ (2:ℝ)^(j-V.L)) (hy : dist y.val x.val ≤ S)
    (h : PairBound β j V.L D) (hc : Local.Charges β x y L t S r j C)
    (ha : ∀ i k, Average β V j x.val y.val (firstTest β N r i k) E)
    (hb : Average β V j x.val y.val (lastTest β N) E) :
    mean ν V N j x.val y.val (backward (G N) (ball x.val L) (ball x.val S)
      (separated x.val t S (τ * Contact.clock ν j)) x y) ≤
        ENNReal.ofReal (constant D C E τ * amplitude ν (2^j)^2) := by
  have hz := Clock.clock_pos β j
  have h₀ := (zero_mean hm hj hD h x y).scale (show (0:ℝ) ≤ 2 by norm_num)
  have h₁ := (Average.two fun i => Average.two fun k =>
    one_mean hm hj hC hs hy hc (ha i k)).scale
      (show 0 ≤ 4 * (τ * Contact.clock ν j)⁻¹ by positivity)
  have h₂ := (two_mean hC (hs.trans (pow_le_pow_right₀ one_le_two (Nat.sub_le ..))) hc hb).scale
    (show 0 ≤ 2 * ((τ * Contact.clock ν j)^2)⁻¹ by positivity)
  have he := h₀.add (h₁.add h₂)
  rw [cancel _ hz ht] at he
  refine (he.mono ?_).bound
  intro U _ W _
  refine (separated_le (G N) _ _ x y U W (x := x.val) (r := t) (S := S) (mul_pos ht hz)).trans_eq ?_
  simp only [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 4),ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),
    ENNReal.ofReal_inv_of_pos (mul_pos ht hz),ENNReal.ofReal_inv_of_pos (sq_pos_of_pos (mul_pos ht hz)),
    ENNReal.ofReal_pow (mul_pos ht hz).le,ENNReal.ofReal_ofNat]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Saving.Reverse
end
