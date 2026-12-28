module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Quantize.Partition
import Mathlib.Tactic.Linarith

/-! An explicit dequantization estimate. Only cells meeting the
bounded observation region need a small oscillation of the Gaussian
density ratio. The entire complementary contribution is paid for
by the tail of the original observation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Quantize

open MeasureTheory StatisticalMechanics.FixedCenter.Five

variable {W E I : Type} [Fintype I]
local notation "Y" => (I → ℝ)

def ratio (F : E → I → ℝ) (p : E × Y) := weight F p / weight (fun _ => 0) p

namespace Partition

variable [MeasurableSpace W] [Fintype W] [MeasurableSingletonClass W]
    [MeasurableSpace E] {π : Measure E} [IsProbabilityMeasure π] (P : Partition W I π)
    {F : E → I → ℝ} {M K δ : ℝ}

def Oscillation (F : E → I → ℝ) (R δ : ℝ) : Prop :=
  ∀ p q, P.word p = P.word q → ‖q.2‖ ≤ R → |ratio F q - ratio F p| ≤ δ

private theorem piece (hδ : 0 ≤ δ) (ho : P.Oscillation F (M + K) δ) :
    ∃ u : W → ℝ, ∀ p, |P.decoder.fill u p - weight F p| ≤
      weight (fun _ => 0) p * δ + tail F (M+K) p := by
  have hh (w : W) : ∃ r : ℝ, ∀ p, P.word p = w →
      |P.decoder.weight p * r - weight F p| ≤ weight (fun _ => 0) p * δ + tail F (M+K) p := by
    by_cases h : ∃ q, P.word q = w ∧ ‖q.2‖ ≤ M + K
    · obtain ⟨q,hq,hr⟩ := h
      refine ⟨P.mass (fun _ => 0) w * ratio F q,fun p hp => ?_⟩
      have h0 := (P.mass_pos (F := fun _ => 0) measurable_const w).ne'
      have he : P.decoder.weight p = weight (fun _ => 0) p *
          (P.mass (fun _ => 0) w)⁻¹ := by rw [← hp]; rfl
      have ht : 0 ≤ tail F (M+K) p := by
        unfold tail
        exact Set.indicator_nonneg (fun x _ => (Quantize.positive F x).le) _
      rw [he,mul_assoc,inv_mul_cancel_left₀ h0]
      have h1 : weight (fun _ => 0) p * ratio F p = weight F p :=
        mul_div_cancel₀ _ (Quantize.positive _ p).ne'
      rw [← h1,← mul_sub,abs_mul,abs_of_pos (Quantize.positive _ _)]
      exact (mul_le_mul_of_nonneg_left (ho p q (hp.trans hq.symm) hr)
        (Quantize.positive _ _).le).trans (le_add_of_nonneg_right ht)
    refine ⟨0,fun p hp => ?_⟩
    have hq : p ∈ Prod.snd ⁻¹' outside I (M+K) :=
      lt_of_not_ge fun hq => h ⟨p,hp,hq⟩
    rw [mul_zero,zero_sub,abs_neg,abs_of_pos (Quantize.positive _ _),
      tail,Set.indicator_of_mem hq]
    exact le_add_of_nonneg_left (mul_nonneg (Quantize.positive _ _).le hδ)
  choose u hu using hh
  exact ⟨u,fun p => hu _ p rfl⟩

def loss (F : E → I → ℝ) :=
  ∫ p, |P.decoder.fill (P.decoder.bin (weight F)) p - weight F p| ∂π.prod volume

theorem loss_le (hF : Measurable F) (hb : ∀ e, ‖F e‖ ≤ M) (hk : 0 < K)
    (hδ : 0 ≤ δ) (ho : P.Oscillation F (M + K) δ) :
    P.loss F ≤ 2 * (δ + moment I / K) := by
  obtain ⟨u,hu⟩ := P.piece hδ ho
  refine (P.decoder.approximate (integrable_weight π hF) u).trans
    (mul_le_mul_of_nonneg_left ?_ zero_le_two)
  have hi := (integrable_weight π (F := fun _ : E => (0 : Y)) measurable_const).mul_const δ
  have ht := integrable_tail π hF (M+K)
  refine (integral_mono (((P.decoder.fill_integrable u).sub (integrable_weight π hF)).abs)
    (hi.add ht) hu).trans ?_
  rw [integral_add' hi ht,integral_mul_const,total π measurable_const,one_mul]
  exact add_le_add le_rfl (tail_le π hF hb hk)

theorem loss_max (hF : Measurable F) : P.loss F ≤ 2 := by
  have hi := P.decoder.fill_integrable (P.decoder.bin (weight F))
  have hf := integrable_weight π hF
  refine (integral_mono ((hi.sub hf).abs) (hi.abs.add hf.abs)
    (fun _ => abs_sub _ _)).trans ?_
  rw [integral_add' hi.abs hf.abs,P.decoder.integral_fill_abs]
  have he (w : W) : 0 < P.decoder.bin (weight F) w := P.mass_pos hF w
  simp_rw [abs_of_pos (he _),abs_of_pos (Quantize.positive F _)]
  rw [P.decoder.sum_bin hf,total π hF,one_add_one_eq_two]

end Partition

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Quantize
end
