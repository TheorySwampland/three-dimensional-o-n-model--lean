module

public import ONModel3D.StatisticalMechanics.LayerBridge.Twist.Slice

/-! After pinning an interface, the exterior factor cancels in the
conditional density of the core, ising-ii/annulus/twist.md, lines 84–96
and os/vector/bridge.md, lines 54–59. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Twist

open MeasureTheory PhaseDiagram

variable {I : Type} [Fintype I] [DecidableEq I] {S T O A : Finset I}
    {W V R : (I → Circle) → ℝ}

theorem pinned_split (hT : T ⊆ A) (hV : Continuous V) (hR : Continuous R)
    (he : ∀ z, W z = V z * R z)
    (hi : ∀ z w, (∀ i ∈ O ∪ T, z i = w i) → V z = V w)
    (ho : ∀ z w, (∀ i ∉ O, z i = w i) → R z = R w) (b : I → Circle) :
    pinned A W b = pinned A V b * pinned A R b := by
  simp only [pinned, he]
  refine integral_independent (disjoint_compl_right (a := O))
    (continuous_curry b (hV.comp (continuous_fixAngles A)))
    (continuous_curry b (hR.comp (continuous_fixAngles A))) ?_ ?_
  · intro z w hz
    refine hi _ _ fun i h => ?_
    by_cases ha : i ∈ A
    · simp [fixAngles, ha]
    · have hv := (Finset.mem_union.mp h).resolve_right (mt (@hT i) ha)
      simp [fixAngles, ha, hz i hv]
  · intro z w hz
    exact ho _ _ fun i h => by simp only [fixAngles, hz i (Finset.mem_compl.mpr h)]

theorem given_eq_of_split (hS : S ⊆ O) (hd : Disjoint O T)
    (hV : Continuous V) (hR : Continuous R) (hv : ∀ z, 0 < V z) (hr : ∀ z, 0 < R z)
    (he : ∀ z, W z = V z * R z)
    (hi : ∀ z w, (∀ i ∈ O ∪ T, z i = w i) → V z = V w)
    (ho : ∀ z w, (∀ i ∉ O, z i = w i) → R z = R w) (a b : I → Circle) :
    given S T W a b = given S T V a b := by
  have hW : Continuous W := (funext he).symm ▸ hV.fun_mul hR
  have hw (z) : 0 < W z := (he z).symm ▸ mul_pos (hv z) (hr z)
  have hout : pinned (S ∪ T) R (fixAngles S a b) = pinned T R b := by
    rw [← pinned_twice (hd.mono_left hS) hR]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    dsimp only
    rw [fixAngles_comm (hd.mono_left hS)]
    exact ho _ _ fun i h => ite_eq_right (mt (@hS i) h)
  apply mul_right_cancel₀ (pinned_pos T hW hw b).ne'
  rw [given_mul S T hW hw, pinned_split (Finset.Subset.refl T) hV hR he hi ho,
    ← mul_assoc, given_mul S T hV hv, joint, joint,
    pinned_split Finset.subset_union_right hV hR he hi ho, hout]

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Twist
end
