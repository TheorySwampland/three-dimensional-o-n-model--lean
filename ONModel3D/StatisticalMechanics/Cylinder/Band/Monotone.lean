module

public import ONModel3D.StatisticalMechanics.Cylinder.Band.Cross
import Mathlib.Tactic

/-! Convexity from the two mirrors and symmetry around half the period
give monotonicity up to the opposite layer. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Band

theorem decreasing {f : ℕ → ℝ} {M d e : ℕ}
    (hs : ∀ j ≤ M, f (M-j) = f j)
    (hc : ∀ j, j+2 ≤ M → 2*f (j+1) ≤ f j + f (j+2))
    (h : d ≤ e) (he : 2*e ≤ M) : f e ≤ f d := by
  have hd (i j : ℕ) (hij : i ≤ j) (hj : j < M) :
      f (i+1) - f i ≤ f (j+1) - f j := by
    induction j, hij using Nat.le_induction with
    | base => exact le_rfl
    | succ j _ ih =>
      exact (ih (by omega)).trans (by linarith only [hc j (by omega)])
  have hstep (j : ℕ) (hj : 2*(j+1) ≤ M) : f (j+1) ≤ f j := by
    have h' := hd j (M-(j+1)) (by omega) (by omega)
    rw [show M-(j+1)+1 = M-j by omega,hs j (by omega),hs (j+1) (by omega)] at h'
    linarith only [h']
  induction e, h using Nat.le_induction with
  | base => exact le_rfl
  | succ e _ ih => exact (hstep e he).trans (ih (by omega))

variable {N L : ℕ+} {n d e : ℕ} [NeZero n] {β : ℝ} {F : Row N L n → ℝ}

theorem cross_convex (hβ : 0 ≤ β) (hL : Even L.val) (hF : Continuous F)
    (hd : d+2 ≤ L.val) :
    2 * cross β F F ((d+1:ℕ) : ZMod L.val) ≤
      cross β F F d + cross β F F ((d+2:ℕ) : ZMod L.val) := by
  have h := cross_pair hβ hL hF hF (show d%2 ≤ 1 by omega)
    (show 2*(d/2)+d%2 ≤ L.val by omega) (show 2*(d/2+1)+d%2 ≤ L.val by omega)
  rw [show d/2+(d/2+1)+d%2 = d+1 by omega,
    show d/2+d/2+d%2 = d by omega,show d/2+1+(d/2+1)+d%2 = d+2 by omega] at h
  exact (mul_le_mul_of_nonneg_left (le_abs_self _) zero_le_two).trans h

theorem cross_symm (β : ℝ) (F : Row N L n → ℝ) (hd : d ≤ L.val) :
    cross β F F ((L.val-d:ℕ) : ZMod L.val) = cross β F F d := by
  rw [Nat.cast_sub hd,ZMod.natCast_self,zero_sub,cross_neg]

theorem cross_mono (hβ : 0 ≤ β) (hL : Even L.val) (hF : Continuous F)
    (h : d ≤ e) (he : 2*e ≤ L.val) : cross β F F e ≤ cross β F F d :=
  decreasing (f := fun j => cross β F F j)
    (fun _ hj => cross_symm β F hj) (fun _ hj => cross_convex hβ hL hF hj) h he

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Band
end
