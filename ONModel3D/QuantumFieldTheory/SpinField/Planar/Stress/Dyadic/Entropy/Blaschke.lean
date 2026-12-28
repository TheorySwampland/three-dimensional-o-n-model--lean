module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Entropy.Blaschke.Estimate
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quantitative propagation from positive integer samples

A bounded holomorphic function on the right half-plane is small at
a consecutive stretch of the mesh of spacing `1 / n`. Its value nearer
the boundary retains an exponential gain in the smaller of the sample
exponent and the mesh resolution. All constants are uniform in the
sample interval subject to the stated geometric bounds.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Reverse

open Blaschke

private theorem capacity {A B : ℝ} (hA : 0 < A) (hB : 0 < B) :
    ∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ) (H s : ℝ), 0 ≤ H → 0 < s → s ≤ B →
      ∃ N : ℕ, (N : ℝ) ≤ A * n / 2 ∧ 2 * (4 * B / A * N) + 2 * N ≤ H ∧
        c * s * min H (n : ℝ) ≤ s / B * N + 1 := by
  let K := 4 * B / A
  have hK : 0 < K := by unfold K; positivity
  let t := min (A / 2) ((2 * K + 2)⁻¹)
  have ht : 0 < t := by unfold t; positivity
  refine ⟨t / B, div_pos ht hB, ?_⟩
  intro n H s hH hs hsB
  let Z := min H (n : ℝ)
  have hZ : 0 ≤ Z := le_min hH (Nat.cast_nonneg _)
  let N := ⌊t * Z⌋₊
  have hN : (N : ℝ) ≤ t * Z := Nat.floor_le (mul_nonneg ht.le hZ)
  have hN' : t * Z < (N : ℝ) + 1 := Nat.lt_floor_add_one _
  refine ⟨N, hN.trans ?_, ?_, ?_⟩
  · exact (mul_le_mul (min_le_left _ _) (min_le_right _ _) hZ (half_pos hA).le).trans_eq
      (by ring)
  · have h₁ : (N : ℝ) ≤ (2 * K + 2)⁻¹ * H :=
      hN.trans (mul_le_mul (min_le_right _ _) (min_le_left _ _) hZ (by positivity))
    have h₂ := (le_inv_mul_iff₀ (by positivity : 0 < 2 * K + 2)).mp h₁
    change 2 * (K * N) + 2 * N ≤ H
    linarith only [h₂]
  · calc
      t / B * s * Z = s / B * (t * Z) := by ring
      _ ≤ s / B * ((N : ℝ) + 1) := mul_le_mul_of_nonneg_left hN'.le (div_pos hs hB).le
      _ ≤ _ := by
        rw [mul_add, mul_one]
        exact add_le_add le_rfl ((div_le_one hB).mpr hsB)

/-- The sample index is an actual positive integer. The conclusion
remains valid for a short interval containing no samples. -/
theorem propagate {A B : ℝ} (hA : 0 < A) (hAB : A ≤ B) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n : ℕ, 0 < n → ∀ a b s M H : ℝ,
      A ≤ a → a + A ≤ b → b ≤ B → 0 < s → s ≤ a / 2 → 0 < M → 0 ≤ H →
      ∀ F : ℂ → ℂ, DifferentiableOn ℂ F {z | 0 < z.re} →
      (∀ z : ℂ, 0 < z.re → ‖F z‖ ≤ M) →
      (∀ j : ℕ, a ≤ (j : ℝ) / n → (j : ℝ) / n ≤ b →
        ‖F ((j : ℂ) / n)‖ ≤ M * Real.exp (-H)) →
      ‖F s‖ ≤ C * M * Real.exp (-(c * s * min H (n : ℝ))) := by
  have hB := hA.trans_le hAB
  obtain ⟨c, hc, hcap⟩ := capacity hA hB
  refine ⟨c, 3 * Real.exp 1, hc, by positivity, ?_⟩
  intro n hn a b s M H ha hab hb hs hsa hM hH F hd hbound hsample
  have hs' : s ≤ a := by linarith only [hs, hsa]
  have hsB : s ≤ B := by linarith only [hs', hA, hab, hb]
  obtain ⟨N, hN, hh, he⟩ := hcap n H s hH hs hsB
  obtain ⟨u, hu, hr, hj⟩ := grid hA ha hab hb hn hN
  have hf (i : ℕ) (hi : i < N) : ‖F (u i)‖ ≤ M * Real.exp (-H) := by
    obtain ⟨j, he⟩ := hj i hi
    obtain ⟨hl, hr'⟩ := hr i hi
    rw [he] at hl hr' ⊢
    rw [Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_natCast]
    exact hsample j hl hr'
  have hg (i : ℕ) (hi : i < N) : s ≤ u i ∧ u i ≤ B :=
    ⟨hs'.trans (hr i hi).1, (hr i hi).2.trans hb⟩
  have ht := hu.estimate (by positivity) hM hh hs hsB hg hd hbound hf
  have he' : Real.exp (-(s / B * N)) ≤ Real.exp (1 + -(c * s * min H (n : ℝ))) :=
    Real.exp_le_exp.mpr (by linarith only [he])
  refine ht.trans ((mul_le_mul_of_nonneg_left he' (by positivity)).trans_eq ?_)
  rw [Real.exp_add]
  ring

/-- The height version, including exact zero samples. -/
theorem propagate_power {A B : ℝ} (hA : 0 < A) (hAB : A ≤ B) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n : ℕ, 0 < n → ∀ a b s M h : ℝ,
      A ≤ a → a + A ≤ b → b ≤ B → 0 < s → s ≤ a / 2 → 0 < M → 0 ≤ h → h ≤ 1 →
      ∀ F : ℂ → ℂ, DifferentiableOn ℂ F {z | 0 < z.re} →
      (∀ z : ℂ, 0 < z.re → ‖F z‖ ≤ M) →
      (∀ j : ℕ, a ≤ (j : ℝ) / n → (j : ℝ) / n ≤ b → ‖F ((j : ℂ) / n)‖ ≤ M * h) →
      ‖F s‖ ≤ C * M * (h ^ (c * s) + Real.exp (-(c * s * n))) := by
  obtain ⟨c, C, hc, hC, hp⟩ := propagate hA hAB
  refine ⟨c, C, hc, hC, ?_⟩
  intro n hn a b s M h ha hab hb hs hsa hM hh hh' F hd hbound hsample
  rcases hh.eq_or_lt with he | hpos
  · refine (hp n hn a b s M n ha hab hb hs hsa hM (Nat.cast_nonneg _)
      F hd hbound (fun j hl hr => (hsample j hl hr).trans
        (mul_le_mul_of_nonneg_left (he.symm.trans_le (Real.exp_pos _).le) hM.le))).trans ?_
    rw [min_self]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left
      (Real.rpow_nonneg hh _)) (mul_pos hC hM).le
  have hH := neg_nonneg.mpr (Real.log_nonpos hh hh')
  have hu := hp n hn a b s M (-Real.log h) ha hab hb hs hsa hM hH F hd hbound
    (by rw [neg_neg, Real.exp_log hpos]; exact hsample)
  refine hu.trans (mul_le_mul_of_nonneg_left ?_ (mul_pos hC hM).le)
  rcases le_total (-Real.log h) (n : ℝ) with hl | hl
  · rw [min_eq_left hl, mul_neg, neg_neg, mul_comm (c * s), ← Real.rpow_def_of_pos hpos]
    exact le_add_of_nonneg_right (Real.exp_pos _).le
  rw [min_eq_right hl]
  exact le_add_of_nonneg_left (Real.rpow_nonneg hh _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Reverse
end
