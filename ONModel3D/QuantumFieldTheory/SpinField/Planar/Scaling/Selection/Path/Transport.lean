module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Bound
import Mathlib.Tactic.Linarith

/-! Passage from a family of short reference paths to a comparison on
one visiting sequence. Only the initial column controls the smallness
needed to absorb the loss of weight. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path

open Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Each path ends at the actual step and at the analytic reference
force evaluated at its starting mesh index. -/
def Transport (T : ℝ → Type*) [∀ r, NormedAddCommGroup (T r)] [∀ r, NormedSpace ℝ (T r)]
    (l : Filter ℕ) (x : ℕ → E) (w d : ℕ → ℝ) (f : E → E) : Prop :=
  ∃ (k : ℕ) (δ C : ℝ) (L ρ : ℕ → ℝ) (P : ℕ → Flow E T),
    0 < δ ∧ 1 < δ * (k + 1 : ℝ) ∧ 0 ≤ C ∧ Tendsto ρ l (𝓝 0) ∧
    ∀ᶠ i in l, L i ≤ C * d i ^ δ ∧ (P i).Bounds k C (w i) (d i) (L i) (ρ i) ∧
      (P i).drift.actual 0 = x (i+1) - x i ∧ (P i).drift.reference 1 = f (x i)

variable {T : ℝ → Type*} [∀ r, NormedAddCommGroup (T r)] [∀ r, NormedSpace ℝ (T r)]
    {l : Filter ℕ} {x : ℕ → E} {w d : ℕ → ℝ} {f : E → E}

/-- The order can be chosen after the exponent of the path length. -/
theorem Transport.of_all_orders {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ k : ℕ, 2 ≤ k → ∃ (C : ℝ) (L ρ : ℕ → ℝ) (P : ℕ → Flow E T),
      0 ≤ C ∧ Tendsto ρ l (𝓝 0) ∧
      ∀ᶠ i in l, L i ≤ C * d i ^ δ ∧ (P i).Bounds k C (w i) (d i) (L i) (ρ i) ∧
        (P i).drift.actual 0 = x (i+1) - x i ∧ (P i).drift.reference 1 = f (x i)) :
    Transport T l x w d f := by
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / δ)
  obtain ⟨C, L, ρ, P, hC, hρ, hp⟩ := h (n + 2) (Nat.le_add_left _ _)
  refine ⟨n+2, δ, C, L, ρ, P, hδ, (div_lt_iff₀' hδ).mp ?_, hC, hρ, hp⟩
  rw [Nat.cast_add, Nat.cast_ofNat]
  linarith only [hn]

theorem Transport.comparison (h : Transport T l x w d f)
    (hx : Tendsto x l (𝓝 0)) (hf : ContinuousAt f 0) (hz : f 0 = 0)
    {K : ℝ} (hK : 0 < K) (hd : ∀ᶠ i in l, 0 ≤ d i ∧ d i ≤ K * ‖f (x i)‖) :
    Comparison l x w f := by
  obtain ⟨k, δ, C, L, ρ, P, hδ, hk, hC, hρ, hp⟩ := h
  have ht := (hf.tendsto.comp hx).norm.const_mul K
  rw [hz, norm_zero, mul_zero] at ht
  have hd₀ : Tendsto d l (𝓝 0) :=
    squeeze_zero' (hd.mono fun _ hi => hi.1) (hd.mono fun _ hi => hi.2) ht
  have hu := (hd₀.rpow_const (Or.inr hδ.le)).const_mul C
  rw [Real.zero_rpow hδ.ne', mul_zero] at hu
  have hM : C ≤ 2 * C + C ^ 2 := by linarith only [hC, sq_nonneg C]
  refine ⟨k, δ, 2 * C + C ^ 2, K, d, L, ρ, fun i => (P i).discrepancy,
    hδ, hk, hC.trans hM, hK, hρ, hd, ?_, ?_⟩
  · filter_upwards [hp, hd] with i hi hi'
    exact ⟨hi.2.1.curve.nonneg, hi.1.trans
      (mul_le_mul_of_nonneg_right hM (Real.rpow_nonneg hi'.1 _))⟩
  filter_upwards [hp, hd, hu.eventually_le_const zero_lt_one] with i hi hi' hL
  obtain ⟨hl, hbound, hstep, href⟩ := hi
  rw [← hstep, ← href]
  exact hbound.table_bound hC hi'.1 (hl.trans hL)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path
end
