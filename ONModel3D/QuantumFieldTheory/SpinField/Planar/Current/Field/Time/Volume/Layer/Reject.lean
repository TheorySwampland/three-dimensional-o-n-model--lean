module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Volume.Bound.Frame
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Volume.Layer.Definition
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Adaptive.VolumeMean

/-! Rejection of a short dipole is charged to the loss of its
initial response. The ordinary axial decay supplies the power of
the layer offset, with constants uniform in the stopping rule. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Volume.Layer

open NonGaussian
open Threshold (axial axial_pos free_at_chi)
open Twist.Row.Retain (Arrival)
open Chart (rowCost rowCost_pos)

private theorem dyadic :
    ∃ γ : ℝ, 0 < γ ∧ γ ≤ 1 ∧ ∀ i t k : ℕ, i+t = k →
      axial model (2^k) ≤ 2 * ((2:ℝ)^t)^(-γ) * axial model (2^i) := by
  obtain ⟨c,hc,ha⟩ := Bridge.Chain.Adaptive.axial_power free_at_chi
  refine ⟨min c 1,lt_min hc one_pos,min_le_right ..,fun i t k hk => ?_⟩
  have hd := ha (2^i) (2^k) (by positivity) (Nat.pow_le_pow_right (by decide) (by omega))
  rw [Nat.cast_pow,Nat.cast_pow,Nat.cast_two,
    show (2:ℝ)^i/2^k = ((2:ℝ)^t)⁻¹ by rw [← hk,pow_add]; field_simp,
    Real.inv_rpow (by positivity),← Real.rpow_neg (by positivity)] at hd
  exact hd.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ one_le_two)
      (neg_le_neg (min_le_left ..))) zero_le_two) (axial_pos free_at_chi _).le)

theorem reject {A ρ : ℝ} (hA : 1 ≤ A) :
    ∃ γ W : ℝ, 0 < γ ∧ γ ≤ 1 ∧ 1 ≤ W ∧ ∀ (N k : ℕ) (S : Arrival) (F : ℝ),
      Ready S ρ A F N k → ∀ t₀, Bad model S k γ W t₀ := by
  obtain ⟨γ,hγ,hγ',ha⟩ := dyadic
  let W := max 1 (16 * rowCost * A)
  refine ⟨γ,W,hγ,hγ',le_max_left ..,fun N k S F h t₀ => ?_⟩
  intro i t hit _ Ω _ μ a p hd
  obtain ⟨δ,hδ⟩ := h.interior
  have hb := Chart.bad_bound free_at_chi h.indexed h.inside h.compare hδ h.clean h.origin
    h.nonneg (by omega : i ≤ k) hd
  refine hb.mono (Filter.Eventually.of_forall fun _ => le_rfl)
    (mul_le_mul_of_nonneg_right ?_ (row_nonneg S k))
  rw [div_le_iff₀ (axial_pos free_at_chi (2^i))]
  have hR := rowCost_pos
  have hA' := zero_lt_one.trans_le hA
  have hi := axial_pos free_at_chi (2^i)
  have hw : 16 * rowCost * A ≤ W := le_max_right ..
  calc
    _ ≤ 4 * rowCost * (A * (((2:ℝ)^k)^3 * axial model (2^k))) :=
      mul_le_mul_of_nonneg_left (Long.Cone.Calm.record_units h.record).2 (by positivity)
    _ ≤ 4 * rowCost * (A * (((2:ℝ)^k)^3 *
        (2 * ((2:ℝ)^t)^(-γ) * axial model (2^i)))) := by gcongr; exact ha i t k hit
    _ = (16 * rowCost * A)/2 * ((2:ℝ)^k)^3 * ((2:ℝ)^t)^(-γ) * axial model (2^i) := by ring
    _ ≤ _ := by gcongr

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Volume.Layer
