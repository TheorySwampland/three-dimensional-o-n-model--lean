module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Leaf.Single
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Envelope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Fixed-order individual moments imply an eventual common budget for the size of a whole word. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Leaf

open Filter Finset Real WordJet PowerSeries
open scoped Classical Topology

variable {k j d : ℕ} {r C₀ δ y H : ℝ} {v : Direction}

variable {a D : ℝ} {p : ℕ}

theorem absorb (ha : 0 < a) (D : ℝ) :
    ∀ᶠ j : ℕ in atTop, D ≤ exp (a*j) :=
  (tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop ha)).eventually_ge_atTop D

theorem budget (k d : ℕ) (ha : 0 < a) (hD : 1 ≤ D) :
    ∀ᶠ j : ℕ in atTop, ∀ t : WordJet.Table, t.legs.card ≤ j →
      (∀ i ≤ k, t.Individual 1 i d (D * exp (a/3*j))) →
      t.moment k 1 d ≤ exp (a*j) := by
  obtain ⟨R,hR,h⟩ := polynomial_budget (D := 48 * (k+1:ℝ)) (show 0 < a/3 by positivity)
    (by linarith only [Nat.cast_nonneg (α := ℝ) k]) (d+1)
  filter_upwards [absorb (show 0 < a/3 by positivity) (R*D)] with j hj t ht hu
  have h₁ := t.moment_le (m := k) fun i hi => hu i (mem_range_succ_iff.mp hi)
  have h₂ := zero_le_one.trans hD
  refine h₁.trans ((mul_le_mul_of_nonneg_right (h j t.legs.card ht) (by positivity)).trans ?_)
  rw [show R*exp (a/3*j)*(D*exp (a/3*j)) = R*D*(exp (a/3*j)*exp (a/3*j)) by ring]
  refine (mul_le_mul_of_nonneg_right hj (by positivity)).trans_eq ?_
  rw [← exp_add,← exp_add]
  congr 1
  ring

theorem smaller (t : WordJet.Table) (h : p ≤ d) : t.moment k 1 p ≤ t.moment k 1 d :=
  sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (t.one_le_size k 1 i) h) (t.q_nonneg _ hi)

theorem length_budget (ha : 0 < a) :
    ∀ᶠ j : ℕ in atTop, (j+1:ℝ) ≤ exp (a*j) := by
  obtain ⟨R,hR,h⟩ := polynomial_budget (D := 1) (half_pos ha) le_rfl 1
  filter_upwards [absorb (half_pos ha) R] with j hj
  have hc := h j j le_rfl
  rw [pow_one,mul_one] at hc
  refine hc.trans ((mul_le_mul_of_nonneg_right hj (exp_pos _).le).trans_eq ?_)
  rw [← exp_add,← add_mul,add_halves]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Leaf
end
