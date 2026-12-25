module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Planar.CountChain
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The linear loss of xy/endpoint.md (5). Along good indices the two-point
function decays no faster than the exceptional indices allow, while the
remainder bound forces a definite rate. Hence the loss grows linearly. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Planar

open Filter QuantumFieldTheory.SpinField.NonGaussian.Budget
open QuantumFieldTheory.SpinField.NonGaussian.ArmLoss

variable {x D e b t : ℕ → ℝ} {C₀ C δ : ℝ}

/-- A linear lower bound for the loss gives a power below two. -/
theorem IsLoss.of_loss (h : IsLoss x D e)
    (hd : ∃ s c : ℝ, 0 < s ∧ 0 < c ∧ ∃ K : ℝ, ∀ᶠ n : ℕ in atTop, c * n - K ≤ s * D n) :
    ∃ c : ℝ, 0 < c ∧ ∃ K : ℝ, ∀ n : ℕ, x n ≤ (2-c) * n + K := by
  obtain ⟨s, c, hs, hc, K, hK⟩ := hd
  obtain ⟨A, hA⟩ := h.close
  obtain ⟨L, hL⟩ := bound_of_eventually (f := fun n : ℕ => x n - (2 - c / s) * n) ⟨K / s + A, by
    filter_upwards [hK] with n hn
    have h₁ : (c * n - K) / s ≤ D n := (div_le_iff₀' hs).mpr hn
    rw [sub_div, mul_div_right_comm] at h₁
    linarith only [h₁, (abs_le.mp (hA n)).2]⟩
  exact ⟨c / s, div_pos hc hs, L, fun n => by linarith only [hL n]⟩

/-- A sequence with cheap good steps and a definite remainder has linear loss.
The threshold of a good step need not be positive. -/
theorem IsLoss.linear (h : IsLoss x D e) (hm : Monotone x) (hg : Growth x C₀)
    (hδ' : δ ≤ 1/2) (hC : 0 ≤ C) (hc : ∀ j, Good x δ j → t j - b j ≤ C)
    (hf : ∀ u v : ℕ, u < v → Good x δ v → b u - t v ≤ (v:ℝ) - u + C)
    (hn : ∀ M : ℕ, 0 < M → ∃ ζ : ℝ, 0 < ζ ∧ ∃ B : ℕ, ∀ u v : ℕ, B ≤ u → u < v →
      v ≤ u + M → Good x δ v → e (v+2) ≤ ζ → b u - t v ≤ C)
    (hb : ∃ σ : ℝ, 0 < σ ∧ ∃ K : ℝ, ∀ᶠ n : ℕ in atTop, b n ≤ (2-σ) * n - x n + K) :
    ∃ c : ℝ, 0 < c ∧ ∃ K : ℝ, ∀ n : ℕ, x n ≤ (2-c) * n + K := by
  obtain ⟨σ, hσ, Kb, hb⟩ := hb
  obtain ⟨N, hN⟩ := eventually_atTop.mp hb
  obtain ⟨A, hA⟩ := h.close
  obtain ⟨K₀, hK₀, hgap⟩ := h.gap (δ := δ) hδ'
  -- the span is fixed before the threshold of the cumulant
  obtain ⟨m, hmσ, hmK, hm0⟩ : ∃ m : ℕ, 16 * C ≤ σ * m ∧ 8 * K₀ ≤ m ∧ 0 < m := by
    obtain ⟨m, hk⟩ := exists_nat_ge (max (16 * C / σ) (8 * K₀))
    have h₁ := (div_le_iff₀' hσ).mp ((le_max_left _ _).trans hk)
    refine ⟨m + 1, ?_, ?_, Nat.succ_pos m⟩ <;> rw [Nat.cast_succ]
    · linarith only [h₁, hσ]
    · linarith only [(le_max_right _ _).trans hk]
  have hmr : (0 : ℝ) < m := Nat.cast_pos.mpr hm0
  obtain ⟨ζ, hζ, B, hB⟩ := hn (2 * m) (by omega)
  obtain ⟨r, hr, hheavy⟩ := h.heavy_le hm hζ
  set P : ℝ := 4 + 2 * m / r with hP
  have hP0 : 0 < P := by positivity
  obtain ⟨ε, hε, hεP, hε2⟩ : ∃ ε : ℝ, 0 < ε ∧ P * ε ≤ σ / 4 ∧ ε ≤ 1 / 2 := by
    refine ⟨min (σ / 4 / P) (1 / 2), lt_min (by positivity) (by norm_num), ?_, min_le_right _ _⟩
    exact (le_div_iff₀' hP0).mp (min_le_left _ _)
  obtain ⟨K₁, hK₁⟩ := h.miss_le hε
  obtain ⟨K₂, hK₂⟩ := hheavy ε hε
  apply h.of_loss
  by_cases hG : ∃ i, max B N ≤ i ∧ Good x δ i
  · obtain ⟨i, hi, hGi⟩ := hG
    set q : ℝ := 4 * C / m with hq
    have hq0 : 0 ≤ q := by positivity
    have hqm : q * m = 4 * C := div_mul_cancel₀ _ hmr.ne'
    have hqσ : q ≤ σ / 4 := by
      rw [hq, div_le_iff₀ hmr]
      linarith only [hmσ]
    have hch := chain (b := b) (G := Good x δ) (H := fun v => ζ < e (v + 2)) (miss_mono D)
      (heavy_mono e ζ) hC hq0 hqm hmK hm0 (fun u v huv hv => heavy_lt huv hv) hgap
      (fun u v huv hv => by linarith only [hf u v huv hv, hc v hv])
      (fun u v hu huv hvm hv he => by linarith only [hB u v hu huv hvm hv (not_lt.mp he), hc v hv])
      ((le_max_left B N).trans hi) hGi
    set Φ : ℝ := b i + (q * i + 4 * miss D i + 2 * m * heavy e ζ i) - (2 * m + 2 * C)
    set K₃ : ℝ := Kb + A + 4 * K₁ + 2 * m / r * K₂ - Φ with hK₃
    -- the loss at a late good index
    have hgood : ∀ v : ℕ, i ≤ v → Good x δ v → σ / 2 * v - K₃ ≤ (1 + P) * D v := by
      intro v hv hGv
      have h₁ : 2 * m * heavy e ζ v ≤ 2 * m / r * (D v + ε * v + K₂) := by
        have h₂ := mul_le_mul_of_nonneg_left (hK₂ v) (by positivity : 0 ≤ 2 * (m : ℝ) / r)
        rwa [← mul_assoc, div_mul_cancel₀ _ hr.ne'] at h₂
      have hv0 : (0 : ℝ) ≤ v := Nat.cast_nonneg v
      have h₃ := mul_le_mul_of_nonneg_right hεP hv0
      rw [hP] at h₃ ⊢
      linarith only [hch v hv hGv, h₁, h₃, hK₁ v, mul_le_mul_of_nonneg_right hqσ hv0,
        hN v ((le_max_right B N).trans (hi.trans hv)), (abs_le.mp (hA v)).1, hK₃]
    refine ⟨1 + P + σ / 2, σ / 4, by positivity, by positivity,
      K₃ + (1 + P) * (C₀ + 2 * A) + σ / 2 * (K₀ + K₁), ?_⟩
    filter_upwards [eventually_ge_atTop i] with n hin
    obtain ⟨g, hig, hgn, hGg, hlast⟩ := exists_last hGi hin
    have h₁ : D g - (C₀ + 2 * A) ≤ D n := by
      linarith only [hg hgn, (abs_le.mp (hA n)).1, (abs_le.mp (hA g)).2]
    have h₂ : (n : ℝ) - g - K₀ ≤ D n + ε * n + K₁ := by
      linarith only [hgap g n hgn hlast, hK₁ n, miss_nonneg D g]
    have h₃ := mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ 1 + P)
    have h₄ := mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ σ / 2)
    have h₅ := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hε2 (Nat.cast_nonneg (α := ℝ) n)) (by positivity : 0 ≤ σ / 2)
    linarith only [h₃, h₄, h₅, hgood g hig hGg]
  · push Not at hG
    refine ⟨1, 1 / 2, one_pos, by norm_num, (max B N : ℕ) + K₀ + K₁, ?_⟩
    filter_upwards [eventually_ge_atTop (max B N)] with n hn'
    have h₁ := hgap (max B N) n hn' fun k hk _ => hG k hk.le
    linarith only [h₁, hK₁ n, miss_nonneg D (max B N),
      mul_le_mul_of_nonneg_right hε2 (Nat.cast_nonneg (α := ℝ) n)]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Planar
end
