module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Projection.Sample
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Loss

/-! A small full-state four-point shortage and a small one-chain exit probability force a quadratic bound on the weakened inner window. The number of labels is fixed for each enlargement. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Projection

open MeasureTheory Sector Prediction
open StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.LeeYang (mean prior Admits projection)
open scoped InnerProductSpace ComplexConjugate
variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
    (g : Graph I E) {q r w : I → ℝ} {a : I}

open LeeYang.Collision (Comparison)
open scoped ENNReal

theorem power_le (hw : 0 ≤ w) (k : ℕ) : power g w 1 k ≤ variance g w 1 ^ k := by
  have hs := variance_nonneg g hw 1
  apply (ENNReal.ofReal_le_ofReal_iff (pow_nonneg hs k)).mp
  change ENNReal.ofReal (family g w k 1) ≤ _
  rw [← iterate_div g hw k zero_le_one le_rfl,ENNReal.ofReal_pow hs]
  exact (ENNReal.div_le_div_right (capped _ (measurable_Z g) _ (mix_cap g hw)
    zero_le_one le_rfl) _).trans_eq
      (ENNReal.mul_div_cancel_right (Z_pos g _).ne' (Z_top g _))

variable {e : ℝ} {P : List I → Prop}

theorem comparison (hw : 0 ≤ w) (hq : 0 ≤ q) (hQ : q ≤ 1)
    (hp : ∀ u : List I, P u → ∀ i ∈ u, q i = 1)
    (h : ∀ a b, w a ≠ 0 → w b ≠ 0 →
      ENNReal.ofReal (response g 1 a b) ≤ Chain.kept g P a b + ENNReal.ofReal e)
    (he : 0 ≤ e) :
    Comparison (power g w 1) (power g w q) (variance g w 1) ((∑ a, w a)^2 * e) := by
  have hs := variance_nonneg g hw 1
  refine ⟨hs,by positivity,fun _ => family_nonneg g hw _ _,fun _ => family_mono g hw _ hQ,
    power_le g hw,?_⟩
  intro n
  cases n with
  | zero => simp [power_zero]
  | succ k =>
    have h₀ := mul_le_mul_of_nonneg_left (family_loss g hw hq hQ hp h he k) hs
    rw [power,power,pow_succ,Nat.cast_succ]
    linarith only [h₀]

theorem margin (hw : 0 ≤ w) (hq : 0 ≤ q) (hQ : q ≤ 1)
    (hp : ∀ u : List I, P u → ∀ i ∈ u, q i = 1)
    (h : ∀ a b, w a ≠ 0 → w b ≠ 0 →
      ENNReal.ofReal (response g 1 a b) ≤ Chain.kept g P a b + ENNReal.ofReal e)
    (he : 0 ≤ e) {n : ℕ} (hn : 2 ≤ n) (hv : 0 < variance g w 1)
    (h₀ : (n:ℝ)^2 * shortage g w 1 ≤ variance g w 1 ^ 2)
    (h₁ : 4*(n:ℝ)*((∑ a, w a)^2 * e) ≤ variance g w 1) :
    (n:ℝ) * Real.sqrt (shortage g w q) ≤ 12 * variance g w 1 := by
  obtain ⟨k,rfl⟩ : ∃ k, n = k+2 := ⟨n-2,by omega⟩
  rw [Nat.cast_add,Nat.cast_two] at h₀
  exact sample_result g hw hQ hn hv
    ((comparison g hw hq hQ hp h he).second_half hv (start_lower g hw hv h₀) h₁)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Projection
end
