module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Response.Improve
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Response.Translate
import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Response.Power

/-! At a regular temperature a fixed local cosine cannot be detected
at a rate slower than the inverse volume on a positive density of
translates. Normalizations need only have a polynomial lower bound.
All constants are independent of the dyadic index. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Response

open Filter PhaseDiagram Synchronous
open QuantumFieldTheory.SpinField.NonGaussian.Bridge

variable {β b ρ c M : ℝ} {p : XY.Charge Site} {L : Finset LatticeBond}
  {ι : Type*} {Y : ι → ℕ → Reading}

/-- A detector at length `R` uses a single positive normalization
`A` for both the outer mean and the translated covariances. -/
def Detects (β : ℝ) (p : XY.Charge Site) (ρ c M : ℝ) (k : ℕ) (X : Reading) (R : ℝ) : Prop :=
  ∃ (A : ℝ) (S : Finset Site), 1 ≤ A * R^k ∧ X XY.aligned ≤ M ∧ mean X β ≤ M * A ∧
    c * R^3 ≤ S.card ∧ ∀ x ∈ S, c * R^(-ρ) * A ≤
      cov (XY.freeState β) X (cosine (Arm.relabel (x + ·) p))

/-- The local comparison forces a large response on each detected translate. -/
theorem Improve.lower (hi : Improve β p L) (hβ : 0 ≤ β) (hρ : ρ < 3) (hc : 0 < c)
    (M : ℝ) (k : ℕ) :
    ∃ s : ℝ, s < 3 ∧ ∀ᶠ n : ℕ in atTop, ∀ (X : Reading) (A : ℝ), IsTest X →
      1 ≤ A * ((2:ℝ)^n)^k → X XY.aligned ≤ M → ∀ x : Site,
      c * ((2:ℝ)^n)^(-ρ) * A ≤ cov (XY.freeState β) X (cosine (Arm.relabel (x + ·) p)) →
      ((2:ℝ)^n)^(-s) * A ≤ raw X β (L.image (fun e => (x + e.1, e.2))) := by
  obtain ⟨s, δ, hs, hδ, hδ', he⟩ := choose_exponent hρ k
  obtain ⟨C, hC, hcmp⟩ := hi δ hδ hδ'
  refine ⟨s, hs, ?_⟩
  filter_upwards [small_loss hc he (C * M^δ)] with n hn X A hX hA hM x hx
  have hp : 0 < A := pos_of_mul_pos_left (zero_lt_one.trans_le hA) (by positivity)
  by_contra! h
  have hv := (mean_nonneg hX hβ).trans (mean_le_aligned hX β)
  have hpow := power_loss (by positivity : 0 < (2:ℝ)^n) hp hA (raw_nonneg hX hβ _)
    h.le hv hM hC.le hδ hδ'
  exact (not_lt_of_ge ((hx.trans (hcmp x X hX)).trans hpow)) (mul_lt_mul_of_pos_right hn hp)

/-- The collection of translates need not be a cube or have disjoint supports. -/
theorem Regular.exclude (h : Regular Y b β) (hY : ∀ i n, IsTest (Y i n))
    (hb : 0 ≤ b) (hβ : 0 ≤ β) (hi : Improve β p L) (hρ : ρ < 3) (hc : 0 < c)
    (M : ℝ) (k : ℕ) (i : ι) :
    ∀ᶠ n in atTop, ¬ Detects β p ρ c M k (Y i n) ((2:ℝ)^n) := by
  obtain ⟨s, hs, hlow⟩ := hi.lower hβ hρ hc M k
  filter_upwards [h i k, hlow, cubic_lt_dyadic hc hs (L.card * (M + (1 + M)))]
    with n hu hl hgap
  rintro ⟨A, S, hA, hM, hm, hS, hdet⟩
  let R := (2:ℝ)^n
  have hp : 0 < A := pos_of_mul_pos_left (zero_lt_one.trans_le hA) (by positivity)
  have hR : 0 < R := by unfold R; positivity
  have hs₁ : c * R^(3-s) * A ≤
      ∑ x ∈ S, raw (Y i n) β (L.image (fun e => (x + e.1, e.2))) := by
    have hcmp := Finset.sum_le_sum fun x hx =>
      hl (Y i n) A (hY i n) hA hM x (hdet x hx)
    rw [Finset.sum_const, nsmul_eq_mul] at hcmp
    refine le_trans ?_ hcmp
    calc
      _ = c * R^3 * (R^(-s) * A) := by
        rw [sub_eq_add_neg, Real.rpow_add hR, Real.rpow_ofNat]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hS (by positivity)
  have hs₂ := hs₁.trans (translate_sum_le L S hu)
  have hupper := add_le_add hm (offset_le (hY i n) hM hb k n hA)
  rw [← add_mul] at hupper
  have hfinal := hs₂.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hupper (by positivity)) (by positivity))
  apply not_lt_of_ge hfinal
  calc
    _ = L.card * (M + (1 + M)) * (n + 1 : ℝ)^3 * A := by ring
    _ < _ := mul_lt_mul_of_pos_right hgap hp

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Response
end
