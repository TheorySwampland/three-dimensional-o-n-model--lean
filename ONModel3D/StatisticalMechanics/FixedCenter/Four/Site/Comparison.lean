module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Site.Kernel
import Mathlib.Tactic

/-! The factor left by deleting the pendant is independent of its spin.
The conditional second-harmonic numerator lies between fixed multiples
of the same factor times the product of the two squared coordinates. -/

@[expose] public section
noncomputable section

namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Site

open MeasureTheory Moderate
open Moderate.Site (sliceLaw slice_integrable abs_spin_le)
open Large.Radial (slant slant_pos)

private theorem compare_product {A B M P z w D L : ℝ} (hD : 0 ≤ D)
    (ha : 0 ≤ A ∧ A * z ^ 2 ≤ M ∧ M ≤ Real.exp 2 * (A * z ^ 2))
    (hb : 0 ≤ B ∧ B * w ^ 2 ≤ P ∧ P ≤ Real.exp 2 * (B * w ^ 2))
    (hL : -1 ≤ L ∧ L ≤ 2) :
    0 ≤ D * A * B ∧
    Real.exp (-1) * (D * A * B) * (z ^ 2 * w ^ 2) ≤ D * Real.exp L * M * P ∧
    D * Real.exp L * M * P ≤ Real.exp 6 * (D * A * B) * (z ^ 2 * w ^ 2) := by
  have hA := ha.1
  have hB := hb.1
  have hM := (mul_nonneg hA (sq_nonneg _)).trans ha.2.1
  have hP := (mul_nonneg hB (sq_nonneg _)).trans hb.2.1
  refine ⟨by positivity, ?_, ?_⟩
  · calc
      _ = D * Real.exp (-1) * (A * z ^ 2) * (B * w ^ 2) := by ring
      _ ≤ _ := by gcongr <;> first | exact ha.2.1 | exact hb.2.1 | exact hL.1
  · calc
      _ ≤ D * Real.exp 2 * (Real.exp 2 * (A * z ^ 2)) * (Real.exp 2 * (B * w ^ 2)) := by
        gcongr <;> first | exact ha.2.2 | exact hb.2.2 | exact hL.2
      _ = _ := by
        rw [show Real.exp 6 = Real.exp 2 * Real.exp 2 * Real.exp 2 by
          rw [← Real.exp_add, ← Real.exp_add]; norm_num]
        ring

variable {N : ℕ+} {a b : Fin N}
  {T : Type} [AddCommGroup T] [Fintype T] [DecidableEq T]
  (β : ℝ) (p : Site →+ T) (s h : ℝ) (x : T)

def insertAvg (k : Fin N) : (Vertex T → Spin N) → ℝ :=
  Large.Sign.average k (sourceTerm k source (sink p) (bonds β x) (fieldAt h x) (.inl x) (h * slant))

def prefactor (a b : Fin N) (τ : Vertex T → Spin N) : ℝ :=
  2 * Real.exp (base β p s x a b τ) * insertAvg β p h x a τ * insertAvg β p h x b τ

theorem continuous_prefactor (a b : Fin N) : Continuous (prefactor β p s h x a b) := by
  have hc (k : Fin N) : Continuous (insertAvg β p h x k) :=
    Large.Sign.continuous_average (continuous_sourceTerm _ _ _ _ _ _ _)
  exact ((continuous_const.mul (continuous_base β p s x a b).rexp).mul (hc a)).mul (hc b)

variable {β s h} (hab : a ≠ b) (hβ : 0 ≤ β) (hs : 0 ≤ s) (hs1 : s ≤ 1)
  (hh : 0 ≤ h) (hh1 : h ≤ 1)

include hab hβ hs hs1 hh hh1 in
theorem kernel_bounds (t : Spin N) (τ : Vertex T → Spin N) :
    0 ≤ prefactor β p s h x a b τ ∧
    Real.exp (-1) * prefactor β p s h x a b τ * pair a b t ≤ kernel β p s h x a b t τ ∧
    kernel β p s h x a b t τ ≤ Real.exp 6 * prefactor β p s h x a b τ * pair a b t := by
  have hl : h * slant ≤ 1 := (mul_le_of_le_one_left slant_pos.le hh1).trans (Real.cos_le_one _)
  have he (k : Fin N) := response_bounds k source (sink p) (bonds_nonneg hβ x)
    (fieldAt_nonneg hh x) (.inl x) (mul_nonneg hh slant_pos.le) hl (abs_spin_le t k) τ
  have hq := compare_product (D := 2 * Real.exp (base β p s x a b τ)) (by positivity)
    (he a) (he b) (local_bounds hab hs hs1 (τ (.inl x)) t)
  rw [kernel, common, Real.exp_add, ← mul_assoc 2]
  exact hq

variable (S : Finset (Vertex T)) (σ : Vertex T → Spin N)

include hβ hs hs1 hh hh1 in
theorem sym_bounds (t : Spin N) :
    let P := ∫ τ, prefactor β p s h x a b τ ∂sliceLaw hab S σ
    let F := sym a (sym b (probe β p s h x hab S σ)) t
    0 ≤ P ∧ Real.exp (-1) * P * pair a b t ≤ F ∧ F ≤ Real.exp 6 * P * pair a b t := by
  have hp := slice_integrable hab S σ (continuous_prefactor β p s h x a b)
  have hf := slice_integrable hab S σ (continuous_kernel β p s h x a b t)
  have he := kernel_bounds p x hab hβ hs hs1 hh hh1 t
  dsimp only
  rw [sym_probe, ← integral_const_mul, ← integral_mul_const,
    ← integral_const_mul, ← integral_mul_const]
  exact ⟨integral_nonneg fun τ => (he τ).1,
    integral_mono ((hp.const_mul _).mul_const _) hf (fun τ => (he τ).2.1),
    integral_mono hf ((hp.const_mul _).mul_const _) (fun τ => (he τ).2.2)⟩

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Site
