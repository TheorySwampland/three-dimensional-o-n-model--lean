module

public import ONModel3D.StatisticalMechanics.Cylinder.Parts.Definition
public import ONModel3D.StatisticalMechanics.Cylinder.Parts.Variation
public import ONModel3D.StatisticalMechanics.Cylinder.Conditional.Form.Estimate
public import ONModel3D.StatisticalMechanics.Cylinder.Conditional.Form.Residual
import Mathlib.Tactic

/-! The same sign-tail estimate suffices for all symmetric forms
with bounded absolute row sums and bounded centering coefficients.
The price is independent of the coefficients and the period. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Parts

open Finset Conditional.Form
open FixedCenter.Large.Sign (Blind flip flip_other)
open LayerBridge.Capacity (Changes)
open Sign (action axis)
open Conditional (Moves bit bit_sq axis_flip)

variable {N : ℕ+} {T : Type} [AddCommGroup T] [Fintype T] [DecidableEq T]
    {β h K : ℝ} {p : Site →+ T} {c : Fin N} {d : T → T → ℝ} {w : T → ℝ}

def form_cost (β K : ℝ) :=
  max ((8 * (49*K))^4) (max (firstCost β K ^ 4) (secondCost β K ^ 4))

theorem form_cost_nonneg (β K : ℝ) : 0 ≤ form_cost β K :=
  le_trans (by positivity : 0 ≤ (8 * (49*K))^4) (le_max_left ..)

theorem form_input (hd : Regular d w) (hβ : 0 ≤ β) (hh : |h| ≤ 1)
    (ht : Conditional.Tail (Ghost.law N β p h) (action β p h) K) :
    ∀ c : Fin N, c ≠ 0 → ∃ C D, Input β p h c d w (f d w β p h c) C D (form_cost β K) := by
  obtain ⟨a,ha⟩ := ht.budget
  intro c hc
  refine ⟨C d w β p h,D d w β p h c,continuous_value d w,continuous_G d w c,
    changes_value hd.symm w hc,continuous_f d w β p h c,fun i => blind_f d w β p h i hc,
    continuous_form_D β p h d w c,changes_form_F β p h hd hc,
    changes_form_load β p h hd hc,form_conditional β p h hd hc,?_,?_,?_,?_,?_⟩
  · exact fun i => ((bound_C hd ha hβ i).continuous.pow 4).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  · exact fun i => (bound_C hd ha hβ i).integral.trans (le_max_left ..)
  · exact fun i => (bound_A hd ha hβ i).integral.trans (le_max_left ..)
  · exact fun i => (bound_f hd ha hβ hh c i).integral.trans
      ((le_max_left ..).trans (le_max_right ..))
  · exact fun i => (bound_D hd ha hβ hh c i).integral.trans
      ((le_max_right ..).trans (le_max_right ..))

theorem form_input' (hd : Regular d w) (hβ : 0 ≤ β) (hh : |h| ≤ 1)
    (ht : Conditional.Tail (Ghost.law N β p h) (action β p h) K) :
    ∀ c : Fin N, c ≠ 0 → ∃ f C D, Input β p h c d w f C D (form_cost β K) :=
  fun c hc => ⟨_,form_input hd hβ hh ht c hc⟩

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Parts
end
