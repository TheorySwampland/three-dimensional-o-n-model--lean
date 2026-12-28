module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Drift.Estimate
import Mathlib.Tactic.Linarith

/-! Closing the comparison along a short path to the zero set.
Its length is controlled by the residual and can vanish identically. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Drift

open Filter
open scoped Topology

variable {l : Filter ℕ} {w d L D ρ : ℕ → ℝ} {δ C : ℝ} {k : ℕ}

/-- The strict inequality on the order makes the Taylor remainder
small relative to the residual. No division by the residual occurs. -/
theorem comparison_error (hδ : 0 < δ) (hk : 1 < δ * (k + 1 : ℝ)) (hC : 0 ≤ C)
    (hd : Tendsto d l (𝓝 0)) (hρ : Tendsto ρ l (𝓝 0))
    (hl : ∀ᶠ i in l, 0 ≤ d i ∧ 0 ≤ L i ∧ L i ≤ C * d i ^ δ)
    (hD : ∀ᶠ i in l, 0 ≤ D i ∧
      D i ≤ ρ i * d i + C * (w i ^ 2 + L i ^ (k+1)) + C * L i * (d i + D i))
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ i in l, D i ≤ η * d i + 2 * C * w i ^ 2 := by
  let q := δ * (k + 1 : ℝ) - 1
  have hq : 0 < q := sub_pos.mpr hk
  have hL : Tendsto L l (𝓝 0) := by
    have ht := (hd.rpow_const (Or.inr hδ.le)).const_mul C
    rw [Real.zero_rpow hδ.ne', mul_zero] at ht
    exact squeeze_zero' (hl.mono fun _ h => h.2.1) (hl.mono fun _ h => h.2.2) ht
  have hs := hL.const_mul C
  rw [mul_zero] at hs
  have ht := (hd.rpow_const (Or.inr hq.le)).const_mul (C * C ^ (k+1))
  rw [Real.zero_rpow hq.ne', mul_zero] at ht
  have hu := ((hρ.add ht).add hs).const_mul 2
  rw [zero_add, zero_add, mul_zero] at hu
  filter_upwards [hl, hD, hs.eventually_le_const (half_pos zero_lt_one),
    hu.eventually_le_const hη] with i hi he hsmall hbound
  have hp : L i ^ (k+1) ≤ C ^ (k+1) * d i ^ q * d i := by
    apply (pow_le_pow_left₀ hi.2.1 hi.2.2 (k+1)).trans_eq
    rw [mul_pow, ← Real.rpow_mul_natCast hi.1, Nat.cast_add, Nat.cast_one,
      show δ * (k + 1 : ℝ) = q + 1 from (sub_add_cancel _ _).symm,
      Real.rpow_add_of_nonneg hi.1 hq.le zero_le_one, Real.rpow_one, mul_assoc]
  linarith only [he.2, mul_le_mul_of_nonneg_left hp hC,
    mul_le_mul_of_nonneg_right hsmall he.1, mul_le_mul_of_nonneg_right hbound hi.1]

/-- At the final point of the comparison path, its discrepancy bounds
the error of the actual displacement. Only an upper bound of the
residual by the force is needed. -/
theorem of_comparison {E : Type*} [NormedAddCommGroup E] {x : ℕ → E}
    {f : E → E} {ε : ℕ → ℝ} {c b K : ℝ}
    (hx : Tendsto x l (𝓝 0)) (hf : ContinuousAt f 0) (hzero : f 0 = 0)
    (hw : Tendsto w l (𝓝 0)) (hn : ∀ᶠ i in l, 0 ≤ w i)
    (hu : ∀ᶠ i in l, ‖x (i+1) - x i‖ ≤ b * w i)
    (hv : ∀ᶠ i in l, 2 * ε i ≤ w i → c * w i ≤ ‖x (i+1) - x i‖)
    (hδ : 0 < δ) (hk : 1 < δ * (k + 1 : ℝ)) (hC : 0 ≤ C) (hK : 0 < K)
    (hρ : Tendsto ρ l (𝓝 0))
    (hd : ∀ᶠ i in l, 0 ≤ d i ∧ d i ≤ K * ‖f (x i)‖)
    (hl : ∀ᶠ i in l, 0 ≤ L i ∧ L i ≤ C * d i ^ δ)
    (he : ∀ᶠ i in l, ‖x (i+1) - x i - f (x i)‖ ≤ D i ∧
      D i ≤ ρ i * d i + C * (w i ^ 2 + L i ^ (k+1)) + C * L i * (d i + D i)) :
    Drift l x w ε f c b := by
  refine ⟨hx, hw, hn, hu, hv, fun η hη => ⟨2 * C, ?_⟩⟩
  have ht := (hf.tendsto.comp hx).norm.const_mul K
  rw [hzero, norm_zero, mul_zero] at ht
  have hd₀ : Tendsto d l (𝓝 0) :=
    squeeze_zero' (hd.mono fun _ h => h.1) (hd.mono fun _ h => h.2) ht
  have hD := comparison_error hδ hk hC hd₀ hρ ((hd.mono fun _ h => h.1).and hl)
    (he.mono fun _ h => ⟨(norm_nonneg _).trans h.1, h.2⟩) (div_pos hη hK)
  filter_upwards [he, hD, hd] with i hi hi' hdi
  refine (hi.1.trans hi').trans (add_le_add ?_ le_rfl)
  refine (mul_le_mul_of_nonneg_left hdi.2 (div_pos hη hK).le).trans_eq ?_
  rw [← mul_assoc, div_mul_cancel₀ _ hK.ne']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Drift
