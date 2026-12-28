module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Volume.Bound.Rate

/-! The expected mass of rejected points and the second moment
of the full clock balance at a quarter of the rejection exponent. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Volume

open MeasureTheory NonGaussian
open Twist.Row.Retain (Arrival)
open Rate (amount scale)


variable {S : Arrival} {ρ A F W γ κ C : ℝ} {k t N : ℕ}

private theorem excess_le {Z M X r : ℝ}
    (hZ : 0 < Z) (hM : 0 < M) (hX : 1 ≤ X) (hr : 0 ≤ r)
    (hW : 0 ≤ W) (hF : 0 ≤ F) (hκ : κ ≤ γ/4) :
    M * X^(γ/4) / (Z * X^(-(γ/2))) * (W * Z * X^(-γ) * r) +
      (M * X^(γ/4))⁻¹ * (F * (A * M)^2 * r) ≤
      (W + F * A^2) * X^(-κ) * M * r := by
  have hx := zero_lt_one.trans_le hX
  have he : X^(γ/4) * X^(-γ) / X^(-(γ/2)) = X^(-(γ/4)) := by
    rw [← Real.rpow_add hx, ← Real.rpow_sub hx]
    congr 1
    ring
  have hi : (X^(γ/4))⁻¹ = X^(-(γ/4)) := (Real.rpow_neg hx.le _).symm
  calc
    _ = W * M * r * (X^(γ/4) * X^(-γ) / X^(-(γ/2))) +
        F * A^2 * M * r * (X^(γ/4))⁻¹ := by field_simp
    _ = (W + F * A^2) * X^(-(γ/4)) * M * r := by rw [he,hi]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hX (neg_le_neg hκ))
        (by positivity)) hM.le) hr

theorem Ready.excess (h : Ready S ρ A F N k) (hW : 0 ≤ W) (hκ : κ ≤ γ/4)
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {a : Ω → S.I} {p : Ω → S.I → ℝ}
    {d : Ω → Site → ℝ} (ha : Dominated S.graph S.q S.a μ a p)
    (hd : ∀ᵐ ω ∂μ, ∀ x ∈ window k, 0 ≤ d ω x ∧ d ω x ≤ 1)
    (hw : Paid μ (fun ω => weighted S (window k) (a ω) (p ω) (d ω))
      (W * cells k * ((2:ℝ)^t)^(-γ) * S.row k))
    (hp : Paid μ (fun ω => future S.graph (window k) S.P (a ω) (p ω)
      (quota (window k) (amount k t γ) (d ω))) (C * scale k t κ * S.row k)) :
    Paid μ (fun ω => future S.graph (window k) S.P (a ω) (p ω) (d ω))
      ((C + (W + F * A^2)) * ((2:ℝ)^t)^(-κ) * unit (2^k) * S.row k) := by
  have hu := unit_pos (t := 2^k) (one_le_pow₀ one_le_two)
  have ht : 0 < unit (2^k) * ((2:ℝ)^t)^(γ/4) := by positivity
  have hr := ha.quota h.nonneg hd (Rate.amount_pos k t γ) ht hp hw h.squared_le
  refine hr.mono (Filter.Eventually.of_forall fun _ => le_rfl) ?_
  have hf := zero_le_one.trans h.positive
  refine (add_le_add (le_refl _) (excess_le (cells_pos k) hu
    (one_le_pow₀ one_le_two) (row_nonneg S k) hW hf hκ)).trans_eq ?_
  unfold scale
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Volume
end
