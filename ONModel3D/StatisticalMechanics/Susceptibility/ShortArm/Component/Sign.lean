module

public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Component.Definition
public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Flag.Continuous
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Sign.Flip
import Mathlib.Tactic

/-! An open edge with nonzero weight has strictly agreeing endpoint signs.
A component consisting of a single zero coordinate may use the positive
sign. Both cases are covered by testing for a nonnegative coordinate. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Component

open ShortArm.Flag
open FixedCenter.Large.Sign (unit)
open ExternalField.Decay (target)

variable {N : ℕ+} {a : Fin N} {Λ : Finset Site} {σ : Pattern N Λ} {β : ℝ}
    {B D : Finset Bond} {t : Site → ℝ} {x y : Site}

theorem same_sign (hD : D ⊆ B) (hw : Flag.weight β B t D ≠ 0) (h : conn D x y) :
    0 ≤ t x ↔ 0 ≤ t y := by
  refine conn_iff h (P := fun z => 0 ≤ t z) fun e he => ?_
  have hp : 0 < t e.1 * t (target e) := by
    by_contra! hn
    exact hw (Finset.prod_eq_zero (hD he) ((ite_eq_left he).trans (prob_zero β hn)))
  rcases mul_pos_iff.mp hp with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · exact iff_of_true h₁.le h₂.le
  exact iff_of_false h₁.not_ge h₂.not_ge

theorem signs (hD : D ⊆ B) (hw : Flag.weight β B (axis a σ) D ≠ 0) :
    ∃ δ : ↥Λ → ℤˣ, ∀ x : ↥Λ, unit (δ (rep D x)) * (σ x).val a = |(σ x).val a| := by
  refine ⟨fun x => if 0 ≤ (σ x).val a then 1 else -1, fun x => ?_⟩
  have he := same_sign hD hw (rep_conn D x)
  rw [axis_of_mem _ _ x.property,axis_of_mem _ _ (rep D x).property] at he
  by_cases hx : 0 ≤ (σ x).val a
  · simp [he.mp hx,abs_of_nonneg hx]
  simp [he.not.mp hx,abs_of_neg (lt_of_not_ge hx),unit]

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Component
