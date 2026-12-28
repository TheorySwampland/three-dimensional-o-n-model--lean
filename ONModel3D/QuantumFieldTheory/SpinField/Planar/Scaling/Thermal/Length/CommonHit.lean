module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Hit

/-! Sum the squared masses of two independent bridges over the
covering boxes. The same free volume must pass all the endpoint
tests. It is enough to detect meetings along arbitrarily large volumes. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length

open Filter
open NonGaussian (betaChi)

/-- Inputs of the two-endpoint argument in aperture/record. The single
bridge estimates are imposed on individual admissible endpoints.
Only the meeting test sees the sum over centers. -/
structure CommonHit (D : ℝ) where
  B : ℕ
  L : ℕ
  a : ℝ
  A : ℝ
  K : ℝ
  radius : 0 < B
  inner : 0 < a
  pos : 0 < K
  detect : ∀ β, ∀ hb : β ∈ Set.Icc (betaChi / 2) betaChi, ∀ i j : ℕ,
    i + L ≤ j → (2 : ℝ)^j * m β ≤ D → ∃ᶠ N in atTop, ∃ Z : Finset Site,
      (Z.card : ℝ) ≤ K * ((2 : ℝ)^j / 2^i)^3 ∧
      g β j ^ 2 ≤ K * ∑ z ∈ Z, meanHit (in_band hb).1.le a A N (B*2^i) j z ^ 2
  relay : ∀ β, ∀ hb : β ∈ Set.Icc (betaChi / 2) betaChi, ∀ i j : ℕ,
    i + L ≤ j → (2 : ℝ)^j * m β ≤ D → ∀ᶠ N in atTop, ∀ z, ∀ e ∈ ends a A j z,
      hit (in_band hb).1.le N (B*2^i) z e ^ 2 * g β i ≤
        K * hit (in_band hb).1.le N (11*(B*2^i)) z e * splitPair β (B*2^i) z e
  outer : ∀ β, ∀ hb : β ∈ Set.Icc (betaChi / 2) betaChi, ∀ i j : ℕ,
    i + L ≤ j → (2 : ℝ)^j * m β ≤ D → ∀ᶠ N in atTop, ∀ z, ∀ e ∈ ends a A j z,
      hit (in_band hb).1.le N (11*(B*2^i)) z e * g β i ≤ K * g β j ^ 2

namespace CommonHit

variable {β D : ℝ} {i j : ℕ}

private theorem single {P Q H u v d W K : ℝ} (hu : 0 ≤ u) (hd : 0 ≤ d)
    (hH : 0 ≤ H) (hK : 0 ≤ K) (h₁ : P^2*u ≤ K*Q*H) (h₂ : Q*u ≤ K*v^2)
    (h₃ : H*d ≤ W) : P^2 * (u^2*d) ≤ K^2 * v^2 * W := by
  calc
    _ = P^2*u*(u*d) := by ring
    _ ≤ K*Q*H*(u*d) := mul_le_mul_of_nonneg_right h₁ (mul_nonneg hu hd)
    _ = K * (Q*u) * (H*d) := by ring
    _ ≤ K * (K*v^2) * (W) :=
      mul_le_mul (mul_le_mul_of_nonneg_left h₂ hK) h₃ (mul_nonneg hH hd) (by positivity)
    _ = _ := by ring

/-- The scale factor is cubic since there is one covering box for the
common hit of the two bridges. The ratio of charges occurs only once. -/
theorem pair (h : CommonHit D) (hb : β ∈ Set.Icc (betaChi / 2) betaChi)
    (hij : i + h.L ≤ j) (hw : (2 : ℝ)^j * m β ≤ D) {W : ℝ}
    (hs : ∀ z, ∀ e ∈ ends h.a h.A j z, splitPair β (h.B*2^i) z e * relative β i ≤ W) :
    g β i ^ 2 * relative β i ≤
      h.K^4 * ((2 : ℝ)^j / 2^i)^3 * W := by
  obtain ⟨N,⟨Z,hZ,hm⟩,hr,ho⟩ := ((h.detect β hb i j hij hw).and_eventually
    ((h.relay β hb i j hij hw).and (h.outer β hb i j hij hw))).exists
  have hK := h.pos
  have hβ := (in_band hb).1
  have hu : 0 < g β i := free_axial_pos hβ _
  have hv : 0 < g β j := free_axial_pos hβ _
  have hd := relative_pos hβ i
  have hn : 0 ≤ W := by
    by_contra! hw
    have he (z : Site) : ends h.a h.A j z = ∅ := by
      refine Finset.eq_empty_iff_forall_notMem.mpr fun e hz => ?_
      exact hw.not_ge ((mul_nonneg (splitPair_nonneg hβ.le) hd.le).trans (hs z e hz))
    simp only [meanHit,he,Finset.sum_empty,zero_div,zero_pow (by decide : (2:ℕ) ≠ 0),
      Finset.sum_const_zero,mul_zero] at hm
    exact (sq_pos_of_pos hv).not_ge hm
  let F (z : Site) := meanHit hβ.le h.a h.A N (h.B*2^i) j z
  have hW (z : Site) : F z ^ 2 * (g β i ^ 2 * relative β i) ≤ h.K^2 * g β j ^ 2 * W :=
    meanHit_bound hβ.le (by positivity) (by positivity) fun e hz =>
      single hu.le hd.le (splitPair_nonneg hβ.le) hK.le (hr z e hz) (ho z e hz)
        (hs z e hz)
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hv)
  calc
    _ ≤ (h.K * ∑ z ∈ Z, F z^2) * (g β i ^ 2 * relative β i) :=
      mul_le_mul_of_nonneg_right hm (by positivity)
    _ = h.K * ∑ z ∈ Z, F z ^ 2 * (g β i ^ 2 * relative β i) := by
      rw [mul_assoc,Finset.sum_mul]
    _ ≤ h.K * (Z.card • (h.K^2 * g β j ^ 2 * W)) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_card_nsmul _ _ _ fun z _ => hW z) hK.le
    _ ≤ h.K * ((h.K * ((2 : ℝ)^j / 2^i)^3) * (h.K^2 * g β j ^ 2 * W)) := by
      rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hZ (by positivity)) hK.le
    _ = _ := by ring

end CommonHit
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length
