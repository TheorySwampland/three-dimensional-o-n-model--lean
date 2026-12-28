module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Weight.Room
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Weight.Decay
import Mathlib.Tactic.Positivity

/-! A single visit and degree, with one refinement range per
graph. Start near the graph scale, then compare with the actual depth. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Weight

open Asymptotics Real Filter Finset

variable {Ω T R : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T]
    [NormedAddCommGroup R] [NormedSpace ℝ R]
    {X : Space Ω T R} {f : ℕ → T} {v : T} {n J : ℕ} {A C c K L : ℝ}

/-- A single coefficient at a single visit. The laws at different
depths are compared only where a graph is admissible. The last
comparison permits measuring the true constant term directly. -/
structure Slice (X : Space Ω T R) (f : ℕ → T) (v : T) (n : ℕ) (A C c K : ℝ) : Prop where
  outside : ∀ x, A < X.size x → ‖X.read x v‖ ≤ K * exp (-c * X.size x)
  terminal : ∀ x, X.size x ≤ A → ‖X.read x (f n - v)‖ ≤ K * exp (-c * n)
  step : ∀ x, X.size x ≤ A → ∀ j ∈ Ico (start C (X.size x)) n,
    ‖X.read x (f j - f (j+1))‖ ≤ K * exp (-c * j)

theorem Slice.component (h : Slice X f v n A C c K) {x : Ω}
    (hx : X.size x ≤ A) (hn : start C (X.size x) ≤ n) :
    Refines c K (start C (X.size x)) (X.read x (f (start C (X.size x)))) (X.read x v) := by
  refine ⟨n, hn, X.read x ∘ f, rfl, ?_, fun j hj => ?_⟩
  · simpa only [map_sub, Function.comp_apply] using h.terminal x hx
  · simpa only [map_sub, Function.comp_apply] using h.step x hx j hj

/-- At the common depth, the same final index and all the intermediate
layers work for the entire retained table. -/
theorem Slice.cut (h : Slice X f v n A C c K) (hK : 0 ≤ K)
    (hL : L ≤ A) (hJ : ∀ t ≤ L, start C t ≤ J) (hn : J ≤ n) :
    Refines c K J (X.mask L (f J)) (X.mask L v) := by
  refine ⟨n, hn, X.mask L ∘ f, rfl, ?_, fun j hj => ?_⟩
  · rw [Function.comp_apply, ← map_sub]
    exact X.mask_bound (by positivity) fun x hx => h.terminal x (hx.trans hL)
  · rw [Function.comp_apply, Function.comp_apply, ← map_sub]
    refine X.mask_bound (by positivity) fun x hx => h.step x (hx.trans hL) j ?_
    exact mem_Ico.mpr ⟨(hJ _ hx).trans (mem_Ico.mp hj).1, (mem_Ico.mp hj).2⟩

/-- Cost for the graph-dependent starting value followed by the
geometric series of successive refinements. -/
def allowanceCost (K K₀ c δ : ℝ) := K₀ * exp (δ/2) + (K / (1 - exp (-c)) + K)

theorem allowanceCost_ge {K₀ δ : ℝ} (hK : 0 ≤ K) (h₀ : 0 ≤ K₀) (hc : 0 < c) :
    K ≤ allowanceCost K K₀ c δ := by
  have h₁ : exp (-c) < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hc)
  exact (le_add_of_nonneg_left (div_nonneg hK (sub_nonneg.mpr h₁.le))).trans
    (le_add_of_nonneg_left (mul_nonneg h₀ (exp_pos _).le))

private theorem slower {d u t : ℝ} (hd : u ≤ d) (ht : 0 ≤ t) :
    exp (-d * t) ≤ exp (-u * t) :=
  Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hd) ht)

theorem Slice.bound (h : Slice X f v n A C c K) {K₀ δ ε : ℝ}
    (hC : 1 ≤ C) (hc : 0 < c) (hK : 0 ≤ K) (h₀ : 0 ≤ K₀)
    (hn : start C A ≤ n)
    (he : ∀ t ≥ (0:ℝ), exp (ε * start C t - δ * t) ≤ exp (δ/2) * exp (-(δ/2) * t))
    (hf : ∀ x, X.size x ≤ A →
      ‖X.read x (f (start C (X.size x)))‖ ≤ K₀ * exp (ε * start C (X.size x) - δ * X.size x))
    (x : Ω) :
    ‖X.read x v‖ ≤ allowanceCost K K₀ c δ * exp (-min (δ/2) c * X.size x) := by
  have hx := X.nonneg x
  have h₁ := slower (min_le_right (δ/2) c) hx
  by_cases hu : X.size x ≤ A
  · have hj := (start_mono hC hu).trans hn
    have hb := (h.component hu hj).bound hc hK
    have hr := lower hC hx
    have h₂ : exp (-c * start C (X.size x)) ≤ exp (-c * X.size x) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hr (neg_nonpos.mpr hc.le))
    have hd : 0 ≤ K / (1 - exp (-c)) + K := by
      have he' : exp (-c) < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hc)
      exact add_nonneg (div_nonneg hK (sub_nonneg.mpr he'.le)) hK
    rw [allowanceCost, add_mul]
    have htri (u v : R) : ‖v‖ ≤ ‖u‖ + ‖u-v‖ := by
      simpa only [sub_sub_cancel] using norm_sub_le u (u-v)
    refine (htri (X.read x (f (start C (X.size x)))) _).trans (add_le_add ?_ ?_)
    · rw [mul_assoc]
      exact (hf _ hu).trans (mul_le_mul_of_nonneg_left ((he _ hx).trans
        (mul_le_mul_of_nonneg_left (slower (min_le_left _ c) hx) (exp_pos _).le)) h₀)
    · exact hb.trans (mul_le_mul_of_nonneg_left (h₂.trans h₁) hd)
  exact (h.outside x (lt_of_not_ge hu)).trans (mul_le_mul
    (allowanceCost_ge hK h₀ hc) h₁ (exp_pos _).le (hK.trans (allowanceCost_ge hK h₀ hc)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Weight
