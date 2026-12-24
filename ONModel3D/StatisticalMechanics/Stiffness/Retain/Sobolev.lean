module

public import ONModel3D.StatisticalMechanics.Stiffness.Retain.Load
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The sum of squares at the representatives over a box is at most the square of its
side times the weighted gradient and the square of the price,
continuity/scalar-variance/potential.md section 3. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Retain

open Filter
open QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Geometry
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
open scoped Classical ENNReal Topology

variable {D : Set Site} {z : Site} {R : ℕ} {u : Site → ℝ} {G : ℝ≥0∞}

theorem sobolev_agent (hD : Tame D) (hR : 0 < R) (hp : price (shifted D z) R ≠ ∞)
    (hd : ∀ᶠ j : ℕ in atTop, ∀ x ∈ move z (box (2 ^ j * R)),
      dist x (agent D x) < ((2 ^ (j/3) : ℕ) : ℝ))
    (hu : Summable fun x => if x ∈ retained D then u x ^ 2 else 0)
    (hG : ∑' e : LatticeBond, ENNReal.ofReal ((u (agent D (target e)) - u (agent D e.1)) ^ 2 /
      weight D e) ≤ G) :
    ENNReal.ofReal (∑ x ∈ move z (box R), u (agent D x) ^ 2) ≤
      ENNReal.ofReal ((R:ℝ) ^ 2) * G * (ENNReal.ofReal 29403 * price (shifted D z) R ^ 2) := by
  have hR' : (0:ℝ) < R := by exact_mod_cast hR
  have hpos := price_pos (one_le_shifted D z) R
  by_cases hG' : G = ∞
  · rw [hG', ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity)).ne', ENNReal.top_mul
      (mul_ne_zero (ENNReal.ofReal_pos.mpr (by norm_num)).ne' (pow_ne_zero 2 hpos.ne'))]
    exact le_top
  let v (x : Site) := u (agent D (z + x))
  have hE (F : Finset LatticeBond) :
      ∑ e ∈ F, (v (target e) - v e.1) ^ 2 / shifted D z e ≤ G.toReal := by
    have hn (e : LatticeBond) : 0 ≤ (v (target e) - v e.1) ^ 2 / shifted D z e :=
      div_nonneg (sq_nonneg _) (zero_le_one.trans (one_le_shifted D z e))
    refine (ENNReal.ofReal_le_iff_le_toReal hG').mp ?_
    rw [ENNReal.ofReal_sum_of_nonneg fun e _ => hn e]
    refine le_trans ?_ hG
    let τ : LatticeBond ↪ LatticeBond := ⟨fun e => (z + e.1, e.2), fun e f h => by
      have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      exact Prod.ext (add_left_cancel h1) h2⟩
    refine le_trans (le_of_eq ?_) (sum_le_tsum (F.map τ))
    rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun e _ => ?_
    have ht : target (τ e) = z + target e := add_assoc _ _ _
    simp only [v, shifted, ht]
    rfl
  have h := box_square_le (one_le_shifted D z) hR hE (mean_agent hD hR hu hd) hp
  rw [move, Finset.sum_map]
  refine (ENNReal.ofReal_le_ofReal h).trans_eq ?_
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_toReal hG', ENNReal.ofReal_pow
    ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hp]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Retain
end
