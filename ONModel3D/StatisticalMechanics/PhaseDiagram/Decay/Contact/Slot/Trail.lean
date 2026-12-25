module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Affinity.Statement
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Wick.Trail

/-! The sum over the paths of distinct slots as a trail between two auxiliary slots
which carry the window, plateau/affinity.md (5). -/

@[expose] public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Slot

open FixedCenter.Large.Wick
open Affinity (route route_eq paths)

variable {ι : Type} [DecidableEq ι] {q c : ι → ι → ℝ} {o : ι} {β : ι → ℝ} {φ : Finset ι → ℝ}
  {S : Finset ι}

theorem trail_route (h1 : ∀ k ∈ S, q k o = 2 * β k) (h2 : ∀ k ∈ S, ∀ l ∈ S, q k l = c k l)
    (n : ℕ) : ∀ T : Finset ι, T.card = n → T ⊆ S → ∀ k ∈ S,
      trail q o φ T k = 2 * route c β φ k T := by
  induction n with
  | zero =>
    intro T hT _ k hk
    obtain rfl := Finset.card_eq_zero.mp hT
    rw [trail_eq, route_eq, h1 k hk]
    simp [mul_assoc]
  | succ n ih =>
    intro T hT hs k hk
    rw [trail_eq, route_eq, h1 k hk, mul_add, Finset.mul_sum, smul_eq_mul, mul_assoc]
    refine congrArg _ (Finset.sum_congr rfl fun l hl => ?_)
    rw [ih _ (by rw [Finset.card_erase_of_mem hl, hT, Nat.add_sub_cancel])
      ((Finset.erase_subset _ _).trans hs) l (hs hl), h2 k hk l (hs hl), smul_eq_mul]
    ring

/-- The trail from the window to itself is the direct contraction and the paths. -/
theorem trail_paths (h0 : ∀ k ∈ S, q o k = 2 * β k) (h1 : ∀ k ∈ S, q k o = 2 * β k)
    (h2 : ∀ k ∈ S, ∀ l ∈ S, q k l = c k l) :
    trail q o φ S o = q o o * φ S + 4 * paths c β φ S := by
  rw [trail_eq, smul_eq_mul, paths, Finset.mul_sum]
  refine congrArg _ (Finset.sum_congr rfl fun k hk => ?_)
  rw [trail_route h1 h2 _ _ rfl (Finset.erase_subset _ _) k hk, h0 k hk, smul_eq_mul]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Slot
