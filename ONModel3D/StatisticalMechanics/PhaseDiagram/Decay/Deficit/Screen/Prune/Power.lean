module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Screen.Prune.Pair
import Mathlib.Tactic.FieldSimp

/-! Linear combinations of overlaps and the odd powers. See non-gaussianity/positive/prune.md (6). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Screen

open MeasureTheory Finset Report

variable {V Ω I : Type} [MeasurableSpace Ω] [Fintype I] {K l : ℕ} {P : Protocol V K}
  {q : V → Ω → ℝ} {μ : Measure Ω} {ξ : Record K} {e : Record K → Ω → ℝ} {U : I → Ω → ℝ}

variable [IsProbabilityMeasure μ]

omit [Fintype I] in
/-- Linear combinations of two bounds for a mean over two samples. -/
theorem pair_combine (hq : Regular q μ) {Φ Φ₁ Φ₂ : Record K → Ω → Record K → Ω → ℝ} {s t : ℝ}
    (h0 : ∀ ξ₁ ω₁ ξ₂, Integrable (Φ ξ₁ ω₁ ξ₂) μ) (h1 : ∀ ξ₁ ω₁ ξ₂, Integrable (Φ₁ ξ₁ ω₁ ξ₂) μ)
    (h2 : ∀ ξ₁ ω₁ ξ₂, Integrable (Φ₂ ξ₁ ω₁ ξ₂) μ)
    (g0 : ∀ ξ₁, Integrable (fun ω₁ => P.cond q μ l (Φ ξ₁ ω₁) ξ) μ)
    (g1 : ∀ ξ₁, Integrable (fun ω₁ => P.cond q μ l (Φ₁ ξ₁ ω₁) ξ) μ)
    (g2 : ∀ ξ₁, Integrable (fun ω₁ => P.cond q μ l (Φ₂ ξ₁ ω₁) ξ) μ)
    (h : ∀ ξ₁ ω₁ ξ₂ ω₂, Φ ξ₁ ω₁ ξ₂ ω₂ ≤ s * Φ₁ ξ₁ ω₁ ξ₂ ω₂ + t * Φ₂ ξ₁ ω₁ ξ₂ ω₂) :
    P.pair q μ l Φ ξ ≤ s * P.pair q μ l Φ₁ ξ + t * P.pair q μ l Φ₂ ξ := by
  rw [Protocol.pair, Protocol.pair, Protocol.pair, ← P.cond_smul, ← P.cond_smul,
    ← P.cond_add hq (fun ξ => (g1 ξ).const_mul _) fun ξ => (g2 ξ).const_mul _]
  refine P.cond_mono hq g0 (fun ξ => ((g1 ξ).const_mul _).add ((g2 ξ).const_mul _)) fun ξ₁ ω₁ => ?_
  rw [← P.cond_smul, ← P.cond_smul,
    ← P.cond_add hq (fun ξ₂ => (h1 ξ₁ ω₁ ξ₂).const_mul _) fun ξ₂ => (h2 ξ₁ ω₁ ξ₂).const_mul _]
  exact P.cond_mono hq (h0 ξ₁ ω₁)
    (fun ξ₂ => ((h1 ξ₁ ω₁ ξ₂).const_mul _).add ((h2 ξ₁ ω₁ ξ₂).const_mul _)) (h ξ₁ ω₁)

/-- All powers of the overlap from the even ones. -/
theorem all_powers (hq : Regular q μ) (he : ∀ ξ, Tame (e ξ)) (h0 : ∀ ξ ω, 0 ≤ e ξ ω)
    (h1 : ∀ ξ ω, e ξ ω ≤ 1) (hU : ∀ i, Tame (U i)) {c : I → ℝ} {w : ℝ} (hw : 1 ≤ w) {n₀ : ℕ}
    (hW : ∀ r, 1 ≤ r → r ≤ n₀ → P.pair q μ l (fun ξ₁ ω₁ ξ₂ ω₂ => e ξ₁ ω₁ * e ξ₂ ω₂ *
      (∑ i, (U i ω₁ - c i) * (U i ω₂ - c i)) ^ (2*r)) ξ ≤ w ^ (2*(2*r))) (n : ℕ) (hn : n ≤ n₀) :
    P.pair q μ l (fun ξ₁ ω₁ ξ₂ ω₂ => e ξ₁ ω₁ * e ξ₂ ω₂ *
      (∑ i, (U i ω₁ - c i) * (U i ω₂ - c i)) ^ n) ξ ≤ w ^ (2*n) := by
  have hX (i : I) (_ : Record K) := tame_sub_const (hU i) (c i)
  have t (n : ℕ) (ξ₁ : Record K) := (tame_cond_pow (P := P) (l := l) (ξ := ξ) (μ := μ) hq n he he hX
    hX ξ₁).integrable (μ := μ)
  have i1 (n : ℕ) (ξ₁ : Record K) (ω₁ : Ω) (ξ₂ : Record K) := (((tame_const (e ξ₁ ω₁)).mul
    (he ξ₂)).mul (tame_pow (tame_sum univ fun i _ => (tame_const (U i ω₁ - c i)).mul (hX i ξ₂))
      n)).integrable (μ := μ)
  have hz : P.pair q μ l (fun ξ₁ ω₁ ξ₂ ω₂ => e ξ₁ ω₁ * e ξ₂ ω₂ *
      (∑ i, (U i ω₁ - c i) * (U i ω₂ - c i)) ^ 0) ξ ≤ 1 := by
    refine P.cond_le hq (t 0) fun ξ₁ ω₁ => P.cond_le hq (i1 0 ξ₁ ω₁) fun ξ₂ ω₂ => ?_
    rw [pow_zero, mul_one]
    exact (mul_le_of_le_one_left (h0 _ _) (h1 _ _)).trans (h1 _ _)
  rcases Nat.eq_zero_or_pos n with rfl | hn0
  · simpa using hz
  have hW' := hW n hn0 hn
  have hpos : 0 < w ^ (2*n) := by positivity
  have h2 := pair_combine (P := P) (l := l) (ξ := ξ) (s := w ^ (2*n) / 2)
    (t := (w ^ (2*n))⁻¹ / 2) hq (i1 n) (i1 0) (i1 (2*n)) (t n) (t 0) (t (2*n))
    fun ξ₁ ω₁ ξ₂ ω₂ => by
      set z := ∑ i, (U i ω₁ - c i) * (U i ω₂ - c i)
      have h3 : z ^ n ≤ w ^ (2*n) / 2 + (w ^ (2*n))⁻¹ / 2 * z ^ (2*n) := by
        have h4 : 0 ≤ (w ^ (2*n))⁻¹ / 2 * (z ^ n - w ^ (2*n)) ^ 2 := by positivity
        have h5 : (w ^ (2*n))⁻¹ / 2 * (z ^ n - w ^ (2*n)) ^ 2 =
            (w ^ (2*n))⁻¹ / 2 * z ^ (2*n) - z ^ n + w ^ (2*n) / 2 := by
          field_simp
          ring
        linarith
      have h6 := mul_le_mul_of_nonneg_left h3 (mul_nonneg (h0 ξ₁ ω₁) (h0 ξ₂ ω₂))
      rw [pow_zero]
      linarith
  refine h2.trans ?_
  have h7 := mul_le_mul_of_nonneg_left hz (by positivity : 0 ≤ w ^ (2*n) / 2)
  have h8 := mul_le_mul_of_nonneg_left hW' (by positivity : 0 ≤ (w ^ (2*n))⁻¹ / 2)
  have h9 : (w ^ (2*n))⁻¹ / 2 * w ^ (2*(2*n)) = w ^ (2*n) / 2 := by
    rw [show 2 * (2*n) = 2*n + 2*n by ring, pow_add]
    field_simp
  linarith

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Screen
end
