module

public import ONModel3D.StatisticalMechanics.Cylinder.Block.Variance
public import ONModel3D.StatisticalMechanics.Cylinder.Torque.Result
import ONModel3D.StatisticalMechanics.Cylinder.Conditional.Form.Residual
import Mathlib.Tactic

/-! Use the actual autocorrelation matrix of the cube, with multiplicities.
Only the total field, the common tail and the rotation estimates enter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Block

open MeasureTheory ProbabilityTheory
open Sign (Space period)

def bound (N : ℕ+) (r : ℕ) (β K J S : ℝ) :=
  Radial.strength N (32 * (49*J)) (factor r (max K (Torque.constant β r S)))

theorem bound_pos (N : ℕ+) (r : ℕ) (β K : ℝ) {J : ℝ} (hJ : 0 < J) (S : ℝ) :
    0 < bound N r β K J S := by
  unfold bound Radial.strength factor
  positivity

variable {N L : ℕ+} {β h K S J : ℝ} {r n : ℕ} [NeZero r]

theorem estimate (hN : 2 ≤ N.val) (hβ : 0 < β) (hL : Even L.val)
    (hK : 0 < K) (hJ : 0 < J) (hS : 0 ≤ S)
    (hn : 0 < n) (hnL : n ≤ L.val) (hsize : (n:ℝ) ≤ (L.val:ℝ) ^ (37/40:ℝ))
    (hh : 1 ≤ h * Fintype.card (Space r L)) :
    let p := period r L
    let μ := Ghost.law N β p h
    let d := Torque.matrix p n
    Radial.Resistance μ β h p (Sign.field β p h) (Sign.conduct β p h) K →
    Conditional.Tail μ (Sign.action β p h) J →
    (∀ c : Fin N, c ≠ 0 → ∃ C D, Parts.Input β p h c d 0
      (Conditional.Form.f d 0 β p h c) C D S) →
    variance (Shape.block p n) μ ≤
      bound N r β K J S * Shape.volume L r * (L.val:ℝ) ^ (19/20:ℝ) := by
  intro p μ d hR ht hi
  have he := Conditional.Form.variance_est (Torque.regular p hn) hβ.le ht
  have hv : (Fintype.card (Space r L) : ℝ) = Shape.volume L r := Shape.card_period L r
  rw [← Torque.value N p n, ← hv]
  refine variance_le (f := Conditional.Form.f d 0 β p h) (B := Torque.constant β r S)
    hN hβ.le hK (by positivity) hn hsize hh hR he hi ?_
  intro c hc
  obtain ⟨_,_,hI⟩ := hi c hc
  exact Torque.bound hβ (NeZero.pos r) hL hn hnL hc hS hI

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Block
end
