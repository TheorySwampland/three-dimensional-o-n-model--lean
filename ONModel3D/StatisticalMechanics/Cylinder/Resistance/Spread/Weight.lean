module

public import ONModel3D.StatisticalMechanics.Cylinder.Resistance.Spread.Family
public import ONModel3D.StatisticalMechanics.Cylinder.Sign.Drag
import Mathlib.Tactic

/-! Each site is charged at most twice in the family of routes.
Consequently a joint lower-tail event costs the number of routes
in the exponential estimate. -/

@[expose] public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Resistance.Spread

open Finset Typical
open Sign (weight_le weight_nonneg weight_anti)

variable {T : Type} [DecidableEq T] {p : Site → T} {r : T → ℝ}
    {s H k : ℕ} {b : Fin 3} {X : Finset Site} {v : Site}

def run (p : Site → T) (H : ℕ) (b : Fin 3) (v x : Site) :=
  (path b x (dest H b x v)).image p

def net (p : Site → T) (H : ℕ) (b : Fin 3) (v : Site) (X : Finset Site) :=
  X.biUnion (run p H b v)

theorem Family.size (hf : Family H k b X) (hs : 20*H ≤ s) (hv : v ∈ cube s) :
    (net p H b v X).card ≤ k * (6*s) := by
  rw [← hf.count]
  refine card_biUnion_le_card_mul _ _ _ fun x hx => ?_
  exact card_image_le.trans ((path_card b x (dest_mem b hs (hf.inside hx) hv)).trans (by omega))

private theorem product_le (hr : 0 ≤ r) (hr' : r ≤ 1) (U V : Finset T) :
    Sign.weight r U * Sign.weight r V ≤ Sign.weight r (U ∪ V) := by
  have h : Sign.weight r (U ∪ V) * Sign.weight r (U ∩ V) =
      Sign.weight r U * Sign.weight r V := prod_union_inter
  rw [← h]
  exact mul_le_of_le_one_right (weight_nonneg ..) (weight_le hr hr' _)

theorem Family.weight (hf : Family H k b X) (hs : 20*H ≤ s) (hv : v ∈ cube s)
    (hp : Set.InjOn p (box (7*s) : Set Site)) (hr : 0 ≤ r) (hr' : r ≤ 1) :
    Sign.weight r (net p H b v X)^2 ≤ ∏ x ∈ X, Sign.weight r (run p H b v x) := by
  have he (x) : run p H b v x = horizontal p H b v x ∪ vertical p H b v x :=
    image_union _ _
  have h₁ : X.biUnion (horizontal p H b v) ⊆ net p H b v X := by
    refine biUnion_mono fun x _ => ?_
    rw [he]
    exact subset_union_left
  have h₂ : X.biUnion (vertical p H b v) ⊆ net p H b v X := by
    refine biUnion_mono fun x _ => ?_
    rw [he]
    exact subset_union_right
  rw [sq]
  refine (mul_le_mul (weight_anti hr hr' h₁) (weight_anti hr hr' h₂)
    (weight_nonneg ..) (weight_nonneg ..)).trans ?_
  rw [Sign.weight,Sign.weight,prod_biUnion (hf.lines hs hv hp),
    prod_biUnion (hf.planes hs hv hp),← prod_mul_distrib]
  apply prod_le_prod₀ (fun _ _ => mul_nonneg (Sign.weight_nonneg ..) (Sign.weight_nonneg ..))
  intro x _
  rw [he]
  exact product_le hr hr' _ _

theorem Family.thin {z : ℝ} (hf : Family H k b X) (hs : 20*H ≤ s) (hv : v ∈ cube s)
    (hp : Set.InjOn p (box (7*s) : Set Site)) (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hz : 0 < z) (hk : 0 < k)
    (h : ∀ x ∈ X, Sign.weight r (run p H b v x) < Real.exp (-(z/8))) :
    Sign.weight r (net p H b v X) < Real.exp (-(z*k/32)) := by
  apply lt_of_pow_lt_pow_left₀ 2 (Real.exp_pos _).le
  refine ((hf.weight hs hv hp hr hr').trans (prod_le_prod₀ (fun _ _ => weight_nonneg ..)
    (fun x hx => (h x hx).le))).trans_lt ?_
  rw [prod_const,hf.count,← Real.exp_natCast_mul,← Real.exp_natCast_mul,Real.exp_lt_exp]
  have hk' : 0 < (k:ℝ) := Nat.cast_pos.mpr hk
  norm_num
  linarith only [mul_pos hz hk']

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Resistance.Spread
