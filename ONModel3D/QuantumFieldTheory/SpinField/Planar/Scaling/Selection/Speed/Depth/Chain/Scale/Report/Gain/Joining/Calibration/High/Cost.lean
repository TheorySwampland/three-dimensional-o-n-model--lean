module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Sheet

/-! A surplus in the auxiliary mark exponent pays for moving the
reading radius from the cubic scale to the chosen spectral gap. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High

open Network Network.Flow Filter
open Critical.Interaction (Kernel)
open Mobius.Table (Kit Sound diagram)
open Diagram (Graph)

variable {κ : Type} [Fintype κ] {A B a Δ C : ℝ} {m : ℕ} {K : Kernel 2} {k : Kit κ}

theorem pay (h : Sound K Δ k A B) (hc : 0 < C) (ha : 0 < a)
    (hs : a * (B⁻¹)^m ≤ markPrice B)
    (hw : ∀ ω : Graph A B, |diagram K Δ k B ω.2.val| ≤
      C ^ Diagram.endpoints ω.1 * (B⁻¹)^(m * Diagram.marks ω.1)) :
    Paid K Δ k A B C a := by
  intro w hl
  have he := hw (Flow.graph h.one_lt.le h.large h.ratio ⟨w,hl⟩)
  change |plot K Δ k B w| ≤ C^Diagram.endpoints (form (kinds w)) *
    (B⁻¹)^(m * Diagram.marks (form (kinds w))) at he
  rw [endpoints_form,marks_form,pow_mul] at he
  change |plot K Δ k B w| ≤ C^w.1 * ((B⁻¹)^m)^count w.2 at he
  rw [weight,abs_mul,abs_of_pos (pow_pos ha _)]
  refine (mul_le_mul_of_nonneg_left he (pow_pos ha _).le).trans ?_
  rw [mul_left_comm,← mul_pow]
  have := h.pos
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hs _) (pow_pos hc _).le

theorem surplus {d : ℝ} (hd : d < (m:ℝ)) :
    ∀ᶠ b : ℝ in atTop, b^d / b^3 * (b⁻¹)^m ≤ markPrice b := by
  have ht := tendsto_rpow_neg_atTop (sub_pos.mpr hd)
  filter_upwards [eventually_gt_atTop (0:ℝ),ht.eventually_le_const (Real.exp_pos (-5))]
    with b hb he
  rw [neg_sub,Real.rpow_sub hb,Real.rpow_natCast] at he
  rw [markPrice,inv_pow,inv_pow,div_eq_mul_inv,mul_right_comm,mul_comm _ ((b^3)⁻¹)]
  exact mul_le_mul_of_nonneg_left (by rwa [← div_eq_mul_inv]) (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High
end
