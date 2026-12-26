module

public import ONModel3D.StatisticalMechanics.Cylinder.Band.Convex
import Mathlib.Tactic

/-! A pair of arbitrary real observables of one transverse layer. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Band

open MeasureTheory PhaseDiagram
open FixedCenter.Large (prismMap)
open Periodic (T law)

variable {N L : ℕ+} {n d : ℕ} [NeZero n] {β : ℝ} {F G : Row N L n → ℝ}

def cross (β : ℝ) (F G : Row N L n → ℝ) (x : ZMod L.val) : ℝ :=
  ∫ σ, F (row 0 σ) * G (row x σ) ∂law N L β n

theorem cross_neg (β : ℝ) (F G : Row N L n → ℝ) (x : ZMod L.val) :
    cross β F G (-x) = cross β F G x := by
  have h := integral_reverse β 0 (fun σ => F (row 0 σ) * G (row x σ))
  simpa only [cross,row_reverse,reflect,Nat.cast_zero,neg_zero,sub_zero,zero_sub] using h

theorem cross_shift (β : ℝ) (hF : Continuous F) (hG : Continuous G) (x y : ZMod L.val) :
    (∫ σ, F (row x σ) * G (row y σ) ∂law N L β n) = cross β F G (y-x) := by
  have h := (stationary_torusLaw N β (prismMap n L.val)).integral_shift (0,x,0)
    ((hF.comp (continuous_row N n 0)).mul (hG.comp (continuous_row N n (y-x))))
  simpa only [cross,Pi.mul_apply,Function.comp_apply,row_shift,add_zero,add_sub_cancel] using h

theorem pair_row (β : ℝ) (hF : Continuous F) (hG : Continuous G) (q x y : ℕ) :
    pair β q (fun σ => F (row (x:ZMod L.val) σ)) (fun σ => G (row (y:ZMod L.val) σ)) =
      cross β F G ((x+y+q:ℕ) : ZMod L.val) := by
  simp only [pair,row_reverse,reflect]
  rw [cross_shift β hF hG,show -(q:ZMod L.val) - y - x = -((x+y+q:ℕ) : ZMod L.val) by
    push_cast; abel,cross_neg]

theorem cross_nonneg (hβ : 0 ≤ β) (hL : Even L.val) (hF : Continuous F) (hd : d ≤ L.val) :
    0 ≤ cross β F F d := by
  have h := pair_nonneg hβ hL (show d%2 ≤ 1 by omega)
    (hF.comp (continuous_row N n ((d/2:ℕ) : ZMod L.val)))
    (depends_row F (show 2*(d/2)+d%2 ≤ L.val by omega))
  change 0 ≤ pair β (d%2) (fun σ => F (row ((d/2:ℕ):ZMod L.val) σ))
    (fun σ => F (row ((d/2:ℕ):ZMod L.val) σ)) at h
  rwa [pair_row β hF hF,show d/2 + d/2 + d%2 = d by omega] at h

theorem cross_pair (hβ : 0 ≤ β) (hL : Even L.val) (hF : Continuous F) (hG : Continuous G)
    {q x y : ℕ} (hq : q ≤ 1) (hx : 2*x+q ≤ L.val) (hy : 2*y+q ≤ L.val) :
    2 * |cross β F G ((x+y+q:ℕ) : ZMod L.val)| ≤
      cross β F F ((x+x+q:ℕ) : ZMod L.val) + cross β G G ((y+y+q:ℕ) : ZMod L.val) := by
  rw [← pair_row β hF hG,← pair_row β hF hF,← pair_row β hG hG]
  exact pair_abs hβ hL hq (hF.comp (continuous_row N n _)) (hG.comp (continuous_row N n _))
    (depends_row F hx) (depends_row G hy)

theorem cross_abs (hβ : 0 ≤ β) (hL : Even L.val) (hF : Continuous F) (hG : Continuous G)
    (hd : d ≤ L.val) :
    2 * |cross β F G d| ≤ cross β F F d + cross β G G d := by
  have hx : 2*(d/2)+d%2 ≤ L.val := by omega
  have h := cross_pair hβ hL hF hG (by omega : d%2 ≤ 1) hx hx
  rwa [show d/2 + d/2 + d%2 = d by omega] at h

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Band
end
