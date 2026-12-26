module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Diagonal.Observation
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Form.Definition
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Pivot.Model
import Mathlib.Tactic

/-! The marked paths are nonnegative. One summation slot of the
auxiliary coefficient controls the real four-coordinate insertion. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Diagonal

open MeasureTheory Finset Moderate
open Moderate.Coupling (Distinct)
open Pivot (J u f)

variable {T : Type} [Fintype T] [AddCommGroup T] [DecidableEq T] {N : ℕ+}
  {β s h t : ℝ} {p : Site →+ T} {a b c d : Fin N} {S : Finset T} {w : T → ℝ}

open Chance (selected)

theorem Hstar_nonneg (hβ : 0 ≤ β) (p : Site →+ T) (hd : Distinct a b c d)
    (hs : 0 ≤ s) (hh : 0 ≤ h) (ht : 0 < t) (ω : T → Bool) (i j : selected ω)
    (ξ : selected ω → ℝ) :
    0 ≤ Weak.Hstar (selected ω) (Record.law (pendantAction β p a b s h)) Sum.inr
      b c d (Chance.source h t ω) i j ξ := by
  rw [Hstar_eq β p hd.ab]
  exact (Pivot.model hβ p hd hs h _ ξ).H_nonneg (lift_nonneg hh ht.le ω) _ _

theorem t_Hstar_le (hβ : 0 ≤ β) (p : Site →+ T) (hd : Distinct a b c d)
    (hs : 0 ≤ s) (hh : 0 ≤ h) (ht : 0 < t) (ω : T → Bool) (i j : selected ω)
    (ξ : selected ω → ℝ) :
    t * Weak.Hstar (selected ω) (Record.law (pendantAction β p a b s h)) Sum.inr
      b c d (Chance.source h t ω) i j ξ ≤
    Form.q β p a b s h c (selected ω) (Chance.source h t ω) i j ξ := by
  refine (mul_le_mul_of_nonneg_right (source_le hh t ω i)
    (Hstar_nonneg hβ p hd hs hh ht ω i j ξ)).trans ?_
  rw [Hstar_eq β p hd.ab]
  exact (Pivot.model hβ p hd hs h _ ξ).M_slot (lift_nonneg hh ht.le ω) _ _

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Diagonal
end
