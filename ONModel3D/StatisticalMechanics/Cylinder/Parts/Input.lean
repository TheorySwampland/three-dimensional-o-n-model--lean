module

public import ONModel3D.StatisticalMechanics.Cylinder.Parts.Projection
import Mathlib.Tactic

/-! Assemble the block integration by parts hypotheses from the
conditional estimates. The only new moment price of differentiation
is the bound on the sum of the absolute values in each row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Parts

open Conditional MeasureTheory
open Sign (action)

variable {T : Type} [AddCommGroup T] [Fintype T] [DecidableEq T] {N : ℕ+}
    {β h K J : ℝ} {p : Site →+ T} {a : T → T → ℝ} {c : Fin N}

def price (β K J : ℝ) := max ((4 * (49 * K)) ^ 4) (max (firstCost β K ^ 4) (J ^ 4))

theorem price_nonneg (β K J : ℝ) : 0 ≤ price β K J :=
  le_trans (by positivity : 0 ≤ (4 * (49 * K)) ^ 4) (le_max_left ..)

theorem input_of_bound (ha : Budget (Ghost.law N β p h) (action β p h) K a)
    (hβ : 0 ≤ β) (hh : |h| ≤ 1) (hc : c ≠ 0)
    (hd : ∀ i, Bound (Ghost.law N β p h) (fun σ => ∑ j, |D β p h c σ i j|) J) :
    Blocks.Input β p h c (f β p h c) (C β p h) (D β p h c) (price β K J) := by
  refine ⟨continuous_f β p h c,fun i => blind_f β p h i hc,continuous_D β p h c,
    changes_F β p h hc,changes_load β p h hc,conditional β p h hc,?_,?_,?_,?_,?_⟩
  · exact fun i => ((ha.bound_C hβ i).continuous.pow 4).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  · exact fun i => (ha.bound_C hβ i).integral.trans (le_max_left ..)
  · exact fun i => (ha.bound_A hβ i).integral.trans (le_max_left ..)
  · exact fun i => (ha.bound_f hβ hh c i).integral.trans
      ((le_max_left ..).trans (le_max_right ..))
  · exact fun i => (hd i).integral.trans ((le_max_right ..).trans (le_max_right ..))

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Parts
end
