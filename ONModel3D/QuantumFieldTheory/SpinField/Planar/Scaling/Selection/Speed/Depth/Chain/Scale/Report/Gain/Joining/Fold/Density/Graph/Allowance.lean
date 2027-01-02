module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Recovery
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Choose the cylinder precision independently of the logarithmic depth multiplier. This pays for the whole graph even after undoing the small radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph

open Filter Finset Real WordJet PowerSeries
open Meet (window depth)
open scoped Classical Topology

variable {A V : ℝ} {w : ℕ → ℝ} {D s : ℕ}

theorem allowance (hA : 1 ≤ A) (hV : 0 ≤ V) (k B M : ℕ) :
    ∃ R : ℕ, ∀ w : ℕ → ℝ, ∀ D ≥ 1, ∀ s, 1 ≤ window w s →
      ∀ u ≤ B*window w s,
      let j := depth w D s
      (A*exp j)^k * (exp (-(R:ℝ)*j)*exp (V*u)) ≤ exp (-(M:ℝ)*j) := by
  obtain ⟨R,hR⟩ := exists_nat_gt ((A+1)*k+V*B+M)
  refine ⟨R,?_⟩
  intro w D hD s hs u hu j
  have hd : (1:ℝ) ≤ D := by exact_mod_cast hD
  have hh : window w s ≤ j :=
    (le_mul_of_one_le_left (zero_le_one.trans hs) hd).trans (Meet.lower_depth w D s)
  have hj := hs.trans hh
  have h₁ : A ≤ exp (A*j) := by
    have ha := le_mul_of_one_le_right (zero_le_one.trans hA) hj
    linarith only [ha,add_one_le_exp (A*j)]
  have h₂ := mul_le_mul_of_nonneg_left
    (hu.trans (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg _))) hV
  have h₃ := mul_le_mul_of_nonneg_right hR.le (Nat.cast_nonneg (α := ℝ) j)
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀
    (mul_nonneg (zero_le_one.trans hA) (exp_pos _).le)
    (mul_le_mul_of_nonneg_right h₁ (exp_pos _).le) k) (by positivity)).trans ?_
  rw [← exp_add,← exp_natCast_mul,← exp_add,← exp_add,exp_le_exp]
  linarith only [h₂,h₃]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph
end
