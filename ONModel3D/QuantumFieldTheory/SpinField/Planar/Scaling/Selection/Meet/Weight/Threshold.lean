module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The first valid refinement depth for a given graph and a
fixed coefficient degree. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Weight

open Asymptotics Real Filter Finset

variable {ι : Type*} {l : Filter ι} {a : ι → ℝ} {C t δ : ℝ}

/-- A fixed degree enters its range of valid refinements at a
linear multiple of one plus the graph complexity. -/
def start (C t : ℝ) : ℕ := ⌈C*(1+t)⌉₊

theorem lower (hC : 1 ≤ C) (ht : 0 ≤ t) : t ≤ start C t :=
  (le_add_of_nonneg_left zero_le_one).trans
    ((le_mul_of_one_le_left (add_nonneg zero_le_one ht) hC).trans (Nat.le_ceil _))

theorem upper (hC : 1 ≤ C) (ht : 0 ≤ t) :
    (start C t : ℝ) ≤ (C+1)*(1+t) := by
  have h₀ := zero_le_one.trans hC
  exact (Nat.ceil_lt_add_one (by positivity : 0 ≤ C*(1+t))).le.trans (by
    rw [add_mul, one_mul]; exact add_le_add_right (le_add_of_nonneg_right ht) _)

/-- At the first valid depth one can choose a small positive growth
exponent and still keep half the reserve in the graph weight. -/
theorem allowance (hC : 1 ≤ C) (hd : 0 < δ) :
    ∃ ε > (0:ℝ), ∀ t ≥ (0:ℝ),
      exp (ε * start C t - δ * t) ≤ exp (δ/2) * exp (-(δ/2) * t) := by
  have h₀ := zero_le_one.trans hC
  let ε := (δ/2)/(C+1)
  have hε : 0 < ε := by unfold ε; positivity
  refine ⟨ε, hε, fun u hu => ?_⟩
  rw [← Real.exp_add, Real.exp_le_exp]
  have he := mul_le_mul_of_nonneg_left (upper hC hu) hε.le
  rw [← mul_assoc, show ε*(C+1) = δ/2 from div_mul_cancel₀ _ (by positivity)] at he
  linarith only [he]

/-- For a fixed degree and graph cutoff choose the common depth large
enough *before* going further out in the filter of actual visits. -/
theorem valid (hC : 1 ≤ C) (ha : PositiveScale l a) (B : ℕ) :
    ∀ᶠ D in atTop, ∀ᶠ s in l, ∀ t : ℝ, t ≤ B * window a s → start C t ≤ depth a D s := by
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [ht.eventually_ge_atTop (C * (1+B))] with D hD
  filter_upwards [ha.large] with s hs
  intro u hu
  apply Nat.ceil_mono
  have he := mul_le_mul_of_nonneg_right hD (zero_le_one.trans hs)
  rw [mul_assoc, add_mul, one_mul] at he
  exact (mul_le_mul_of_nonneg_left (add_le_add hs hu) (zero_le_one.trans hC)).trans he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Weight
