module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Screen.Unit
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Screen.Cross

/-! Convert a common response bound into the control of all replica
configurations. For a path ending at the true leaf, reverse the path
and swap the weights. Its first vertical jump then belongs to v. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Screen

open NonGaussian.Bridge

variable {I E : Type} [Fintype I] [Fintype E] {g : Graph I E}
    {v w a b : I → ℝ} {hv : 0 ≤ v} {hw : 0 ≤ w} {J : I → I → ℝ}

theorem control (h : Screen g v w hv hw J) (hs : Chain.Scale g (v+w) a b) {L u : ℝ}
    (ho : (hs.units J).Rows v L) (hi : (hs.units J).Rows w u)
    (hp : ∀ i j, v i ≠ 0 → w j ≠ 0 → J i j ≤ a i * b j)
    (hq : ∀ i j, w i ≠ 0 → v j ≠ 0 → J i j ≤ a i * b j) :
    Control g v w hv hw (hs.units J) L u := by
  have direct (j : I) (hj : w j ≠ 0) (k : I) (hk : v k ≠ 0) : J k j ≤ a k * b j :=
    hp k j hk hj
  have reverse (j : I) (hj : w j ≠ 0) (k : I) (hk : v k ≠ 0) : J k j ≤ b k * a j := by
    rw [h.symm,mul_comm]
    exact hq j k hj hk
  have clean {i j : I} (hc : (hs.units J).Clean v w i j)
      (k : I) (hk : v k ≠ 0 ∨ w k ≠ 0) : J k j ≤ a k * b j :=
    (hs.units_one_iff J k j).mp (hc k hk).2
  refine {
    outer := ho
    inner := hi
    apart := fun i j hi' hj => (hs.units_one_iff J i j).mpr (hp i j hi' hj)
    reverse := fun i j hi' hj => (hs.units_one_iff J i j).mpr (hq i j hi' hj)
    base := fun i j => (h.base i j).trans (hs.units_le J i j)
    both := fun i j => (h.both i j).trans (hs.units_le J i.2 j.2)
    triple := fun i j => (h.triple i j).trans (hs.units_le J i.2 j.2)
    single := fun i j => (h.single i j).trans (hs.units_le J i.2 j.2)
    rest := fun i j => (h.rest i j).trans (hs.units_le J i.2 j.2)
    cross := fun i j _ hj => h.cross_rest hs (direct j hj) i (by decide)
    back := fun i j _ hj => h.cross_rest hs (direct j hj) i (by decide)
    leaf := ?_
    sibling := ?_
    sibling_rev := fun i j _ hj => h.cross_true hs (direct j hj) i (by decide)
    between := fun i j hne hc => h.cross_both hs (clean hc) i.2 hne
    between_rest := fun i j hne hc => h.cross_rest hs (fun k hk => clean hc k (.inl hk)) i.2 hne
    between_star := fun i j hne hc => h.cross_triple hs (clean hc) i.2 hne }
  · intro i hi'
    rw [response_comm,mul_comm]
    exact h.cross_true hs.swap (reverse i hi') i (by decide)
  · intro i j _ hj
    rw [response_comm,mul_comm]
    exact h.cross_true hs.swap (reverse j hj) i (by decide)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Screen
