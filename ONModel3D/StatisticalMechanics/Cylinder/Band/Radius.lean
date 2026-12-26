module

public import ONModel3D.StatisticalMechanics.Cylinder.Band.Finite
import Mathlib.Tactic

/-! Exchange the two transverse axes and choose a shortest representative
of the larger displacement. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Band

open Increment (wave radius)

variable {N L : ℕ+} {n d : ℕ} [NeZero n] {β δ u v : ℝ} {a : ℕ →₀ ℝ}

theorem response_side (β : ℝ) (i : Fin N) (x y : ZMod L.val) (a : ℕ →₀ ℝ) :
    response L n β i x y a = response L n β i (↑(min x.val (L.val - x.val))) y a := by
  rcases le_total x.val (L.val - x.val) with hx | hx
  · rw [min_eq_left hx,ZMod.natCast_zmod_val]
  rw [min_eq_right hx,Nat.cast_sub (ZMod.val_lt x).le,ZMod.natCast_self,
    ZMod.natCast_zmod_val,zero_sub]
  simp only [response,site_side]

theorem response_swap (β : ℝ) (i : Fin N) (x y : ZMod L.val) (a : ℕ →₀ ℝ) :
    response L n β i x y a = response L n β i y x a := by
  unfold response Finsupp.sum
  refine Finset.sum_congr rfl fun j _ => ?_
  dsimp only
  rw [site_swap β i (j:ZMod n) y x]

omit [NeZero n] in
theorem radius_le (x : Square L) : 2 * radius x ≤ L.val := by
  have := ZMod.val_lt (x 0)
  have := ZMod.val_lt (x 1)
  unfold radius
  omega

theorem radius_bound (hβ : 0 ≤ β) (hL : Even L.val)
    (hδ : 0 < δ) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hA : ∀ θ, |wave a θ| ≤ u)
    (hB : ∀ θ, Real.sin θ ^ 2 ≤ δ → |wave a θ| ≤ v)
    (x : Square L) (hd : d ≤ radius x) (i : Fin N) (k : ℕ) :
    |response L n β i (x 0) (x 1) a| ≤
      v + (u / (4*δ)^k) * finiteMoment L β i k d n := by
  have h := response_bound (n := n) hβ hL hd (radius_le x) hδ hu hv hA hB i k
  rcases le_total (min (x 0).val (L.val - (x 0).val))
      (min (x 1).val (L.val - (x 1).val)) with h' | h'
  · rw [response_swap,response_side]
    simpa only [radius,max_eq_right h'] using h (x 0)
  rw [response_side]
  simpa only [radius,max_eq_left h'] using h (x 1)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Band
end
