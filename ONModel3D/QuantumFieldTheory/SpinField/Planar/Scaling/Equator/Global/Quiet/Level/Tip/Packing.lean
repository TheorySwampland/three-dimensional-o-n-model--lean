module

public import UniqueCFT.Entropy.Pulse.Charge
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.Tactic.Positivity

/-! Pack many copies of a local increment into one monotone sweep.
The comparison parameters need only cover the original distribution
with uniformly bounded loss. No regularity of the algebras along the
sweep is required. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Tip

open MeasureTheory
open UniqueCFT.Entropy.PulseWord.Algebra
open scoped ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {ξ : H} {n : ℕ}

private theorem telescope {P : ℕ → VonNeumannAlgebra H} {Y : VonNeumannAlgebra H}
    (v : Vacuum ξ) (hy : Apart (P n) Y) (hm : Approximable Y)
    (hp : ∀ j < n, P j ≤ P (j+1)) :
    ∑ j ∈ Finset.range n, chargeAt ξ (P j) (P (j+1)) Y = chargeAt ξ (P 0) (P n) Y := by
  have h (k : ℕ) (hk : k ≤ n) : P 0 ≤ P k := by
    induction k with
    | zero => exact le_rfl
    | succ k ih => exact (ih (by omega)).trans (hp k hk)
  induction n with
  | zero => rw [chargeAt_self,Finset.range_zero,Finset.sum_empty]
  | succ n ih =>
    have hi := hp n (Nat.lt_succ_self n)
    rw [Finset.sum_range_succ,v.charge_inclusion (h n (Nat.le_succ n)) hi hy hm,
      ih (hy.mono hi le_rfl) (fun j hj => hp j (by omega)) (fun k hk => h k (by omega))]

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β}
    {c : ℝ≥0∞} {f : α → ℝ≥0∞} {g : ℕ → β → α}
    {P : β → ℕ → VonNeumannAlgebra H} {Y : β → VonNeumannAlgebra H}

private theorem lower_sum (u : ℕ → β → ℝ≥0∞) (n : ℕ) :
    ∑ j ∈ Finset.range n, ∫⁻ z, u j z ∂ν ≤ ∫⁻ z, ∑ j ∈ Finset.range n, u j z ∂ν := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [Finset.sum_range_succ]
    exact (add_le_add ih le_rfl).trans (le_lintegral_add ..)

theorem pack (v : Vacuum ξ) (hg : ∀ j < n, AEMeasurable (g j) ν)
    (hd : ∀ j < n, μ ≤ c • ν.map (g j))
    (hs : ∀ᵐ z ∂ν, Apart (P z n) (Y z) ∧ Approximable (Y z) ∧
      ∀ j < n, P z j ≤ P z (j+1) ∧ f (g j z) ≤ chargeAt ξ (P z j) (P z (j+1)) (Y z)) :
    (n:ℝ≥0∞) * (∫⁻ x, f x ∂μ) ≤ c * ∫⁻ z, chargeAt ξ (P z 0) (P z n) (Y z) ∂ν := by
  have h (j : ℕ) (hj : j ∈ Finset.range n) : (∫⁻ x, f x ∂μ) ≤ c * ∫⁻ z, f (g j z) ∂ν := by
    have hj' := Finset.mem_range.mp hj
    refine (lintegral_mono' (hd j hj') (le_refl f)).trans ?_
    rw [lintegral_smul_measure,smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (lintegral_map_le f (hg j hj')) bot_le
  have hb := Finset.sum_le_sum h
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,← Finset.mul_sum] at hb
  refine hb.trans (mul_le_mul_of_nonneg_left ((lower_sum (fun j z => f (g j z)) n).trans ?_) bot_le)
  refine lintegral_mono_ae ?_
  filter_upwards [hs] with z hz
  rw [← telescope v hz.1 hz.2.1 (fun j hj => (hz.2.2 j hj).1)]
  exact Finset.sum_le_sum fun j hj => (hz.2.2 j (Finset.mem_range.mp hj)).2

theorem per_step {a b : ℝ≥0∞} {d : ℝ} (hd : 0 ≤ d) (hn : 1 ≤ d * n)
    (h : (n:ℝ≥0∞) * a ≤ b) : a ≤ ENNReal.ofReal d * b := by
  have h₁ := ENNReal.ofReal_le_ofReal hn
  rw [ENNReal.ofReal_one,ENNReal.ofReal_mul hd,ENNReal.ofReal_natCast] at h₁
  refine (le_mul_of_one_le_left (bot_le : 0 ≤ a) h₁).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left h bot_le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Tip
end
