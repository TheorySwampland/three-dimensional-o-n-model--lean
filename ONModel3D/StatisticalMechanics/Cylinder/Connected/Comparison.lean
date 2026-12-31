module

public import ONModel3D.StatisticalMechanics.Cylinder.Connected.Cumulant
public import ONModel3D.StatisticalMechanics.Cylinder.Connected.Pair
public import ONModel3D.StatisticalMechanics.Cylinder.Connected.Variance
public import ONModel3D.StatisticalMechanics.Cylinder.Multiplier.Result
import Mathlib.Tactic

/-! Simultaneous comparison of the total variance and all single-frequency
covariances at one choice of block length. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Connected

open MeasureTheory ProbabilityTheory Shape
open Excess (lower upper)
open FixedCenter.Large (prismMap)
open QuantumFieldTheory.SpinField.Critical.Activation (total continuous_total)

variable {N L : ℕ+} {β ρ m δ t B C I : ℝ} {r n : ℕ} [NeZero r]

def remainder (N L : ℕ+) (β ρ m : ℝ) (r : ℕ) [NeZero r] (t : ℝ) :=
  4 * magnetic N L β ρ m r t ^ 2 * variance (total 0) (ensemble N L β ρ m r t) -
    2 * ∑ i : Fin N, ∑ p : Box L r, spectrum N L β ρ m r t i (represent L r p) ^ 2

theorem comparison (hρ : 0 < ρ) (hm : 0 < m) (hd : δ < 1/1000) (ht : lower δ L ≤ t)
    (hB : 0 < B) (hC : 0 < C) (hI : 0 < I)
    (hn : 0 < n) (hn₀ : (L.val:ℝ) ^ (9/10:ℝ) ≤ 2 * n) (hn₁ : (n:ℝ) ≤ (L.val:ℝ) ^ (9/10:ℝ))
    (hb : variance (block (prismMap (r * L.val) L.val) n) (ensemble N L β ρ m r t) ≤
      B * volume L r * (L.val:ℝ) ^ (19/20:ℝ))
    (hc : ∀ (i j : Fin N) (f g : Box L r → ℝ), (∀ x, |f x| ≤ 1) → (∀ x, |g x| ≤ 1) →
      |fourth (ensemble N L β ρ m r t) (Shape.projection i f) (Shape.projection j g)| ≤
        C * volume L r / Shape.field L ρ m t ^ 3)
    (hi : ∀ (i : Fin N) (k : Frequency), fundamental L r k →
      |scaledSpectrum N L β ρ m r t i k| ≤ I * upper δ L / height k ^ 2) :
    let D := I * m^2 / ρ
    let A := (4*C * (m/ρ)^3 / r) * (8 * N.val * (r:ℝ))^2
    |remainder N L β ρ m r t| ≤
      varianceCost (B*r) A (mass N * D^2) (mass N * loss D) * hundredth L ^ 399 ∧
    ∀ (i : Fin N) (p : Box L r),
      |magnetic N L β ρ m r t * covariance (Multiplier.F N L β ρ m r t i p)
        (total 0) (ensemble N L β ρ m r t) + spectrum N L β ρ m r t i (represent L r p)^2| ≤
          covarianceCost (B*r) A (D^2) (loss D) * hundredth L ^ 399 := by
  intro D A
  have hr := NeZero.pos r
  have ha : 0 ≤ A := by unfold A; positivity
  have hbr : 0 ≤ B * r := by positivity
  obtain ⟨h₀,h₁,h₂⟩ := cumulant_bound hr hρ hm hd ht hC N hn hn₀ hn₁
  obtain ⟨hweighted,hsum,hpoint⟩ := pair_bound hn₁ (Multiplier.W L r n)
    (fun i p => spectrum N L β ρ m r t i (represent L r p)) (Multiplier.W_nonneg n)
    (Multiplier.W_le_one n) (Multiplier.one_sub_W_le hn)
    (fun i p => spectrum_bound hρ hm hd hI (hi i _ (fundamental_represent p)))
  have hX := (Multiplier.continuous_block N L r n).memLp_of_hasCompactSupport
    (μ := ensemble N L β ρ m r t) (p := 2) (.of_compactSpace _)
  have hT := (continuous_total (0 : Fin N) (Box L r)).memLp_of_hasCompactSupport
    (μ := ensemble N L β ρ m r t) (p := 2) (.of_compactSpace _)
  have he : Multiplier.U N L β ρ m r t n = fun σ =>
      block (prismMap (r * L.val) L.val) n σ - 2 * magnetic N L β ρ m r t * total 0 σ +
        volume L r * magnetic N L β ρ m r t ^ 2 := rfl
  rw [block_scale] at hb
  constructor
  · have hU := (Multiplier.continuous_U N L β ρ m r t n).memLp_of_hasCompactSupport
      (μ := ensemble N L β ρ m r t) (p := 2) (.of_compactSpace _)
    exact variance_compare hX hU hT he (hundredth_ge L) hbr ha
      (mul_nonneg (mass_nonneg N) (sq_nonneg D)) hb
      ((Multiplier.var_U hc hn (block_le hn₁)).trans h₂) hweighted hsum
  intro i p
  have hF := (Multiplier.continuous_F β ρ m t i p).memLp_of_hasCompactSupport
    (μ := ensemble N L β ρ m r t) (p := 2) (.of_compactSpace _)
  have hv := (Multiplier.var_F hc i p).trans (add_le_add_right h₀ _)
  have hcov := (Multiplier.cov_U_F hc hn (block_le hn₁) i p).trans h₁
  rw [mul_assoc 2] at hcov
  exact covariance_compare hX hF hT he (hundredth_ge L) hbr ha (sq_nonneg D) hb
    hv (hpoint i p).1 hcov (hpoint i p).2

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Connected
end
