module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Magnitude
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Radial
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Continuity of the first singlet energy from fixed-separation
dipole measurements. The leading coefficient is uniformly positive.
Its upper bound is allowed to depend continuously on the law. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared

open Filter
open scoped Topology

private theorem separate {a b c : ℝ} (hab : a < b) (hc : 0 < c) (B : ℝ) :
    ∀ᶠ k : ℕ in atTop, ((2:ℝ)^k)^a * B < ((2:ℝ)^k)^b * c := by
  have ht := ((tendsto_rpow_neg_atTop (sub_pos.mpr hab)).comp
    (tendsto_pow_atTop_atTop_of_one_lt (one_lt_two : (1 : ℝ) < 2))).mul_const B
  rw [zero_mul] at ht
  filter_upwards [ht.eventually_lt_const hc] with k hk
  have hi := mul_lt_mul_of_pos_left hk (show 0 < ((2:ℝ)^k)^b by positivity)
  dsimp only [Function.comp_def] at hi
  rwa [← mul_assoc, ← Real.rpow_add (by positivity), show b + -(b-a) = a by ring] at hi

/-- A single large dyadic separation detects either strict inequality
between the energy at a given law and a test exponent. -/
theorem continuousOn_energy {K : Set (FieldLaw 2)} {E B : FieldLaw 2 → ℝ}
    {F : ℕ → FieldLaw 2 → ℝ} {c : ℝ} (hc : 0 < c) (hb : ContinuousOn B K)
    (hf : ∀ k, ContinuousOn (F k) K)
    (hu : ∀ᶠ k : ℕ in atTop, ∀ Y ∈ K,
      c ≤ ((2:ℝ)^k)^(E Y) * F k Y ∧ ((2:ℝ)^k)^(E Y) * F k Y ≤ B Y) :
    ContinuousOn E K := by
  intro Y hY
  refine tendsto_order.mpr ⟨fun a ha => ?_, fun b hb' => ?_⟩
  · obtain ⟨k, hk, hs⟩ := (hu.and (separate ha hc (B Y))).exists
    have hlt : ((2:ℝ)^k)^a * F k Y < c := by
      apply lt_of_mul_lt_mul_left _ (show 0 ≤ ((2:ℝ)^k)^(E Y) by positivity)
      rw [mul_left_comm]
      exact (mul_le_mul_of_nonneg_left (hk Y hY).2 (by positivity)).trans_lt hs
    filter_upwards [self_mem_nhdsWithin,
      (((hf k Y hY).tendsto).const_mul _).eventually_lt_const hlt] with Z hZ hz
    have hl := (hk Z hZ).1
    have hp := pos_of_mul_pos_right (hc.trans_le hl) (by positivity)
    exact lt_of_not_ge fun hle => hz.not_ge (hl.trans
      (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le
        (one_le_pow₀ one_le_two) hle) hp.le))
  · obtain ⟨k, hk, hs⟩ := (hu.and (separate hb' hc (B Y))).exists
    have hlt : B Y < ((2:ℝ)^k)^b * F k Y := by
      apply lt_of_mul_lt_mul_left _ (show 0 ≤ ((2:ℝ)^k)^(E Y) by positivity)
      rw [mul_left_comm _ (((2:ℝ)^k)^b)]
      exact hs.trans_le (mul_le_mul_of_nonneg_left (hk Y hY).1 (by positivity))
    filter_upwards [self_mem_nhdsWithin, (hb Y hY).tendsto.eventually_lt
      (((hf k Y hY).tendsto).const_mul _) hlt] with Z hZ hz
    obtain ⟨hl, hm⟩ := hk Z hZ
    have hp := pos_of_mul_pos_right (hc.trans_le hl) (by positivity)
    exact lt_of_not_ge fun hle => hz.not_ge ((mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ one_le_two) hle) hp.le).trans hm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared
