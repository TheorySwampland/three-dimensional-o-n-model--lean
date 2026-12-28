module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Pressure.Geometry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Angle.Heated

/-!
# A uniform cost for the exterior graph

The aligned-to-perpendicular pinning ratio can only decrease when
the bonds assigned to the inner graph are removed. A fixed-ratio
annulus comparison on the ambient volume therefore suffices.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Pressure

open Construction Construction.WallGate Construction.WallGate.Angle
open StatisticalMechanics StatisticalMechanics.PhaseDiagram StatisticalMechanics.LayerBridge
open LayerBridge.Twist (graphWeight pinned)
open NonGaussian

theorem pinBound_of_le {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    {x y : E → V} {J L : E → ℝ} {S T : Finset V} {K : ℝ}
    (hL : 0 ≤ L) (hle : L ≤ J) (h : PinBound (graphWeight x y J) S T K) :
    PinBound (graphWeight x y L) S T K := by
  intro a hs ht
  have he := Twist.pinned_ratio (S ∪ T) (Twist.edgeCharge x y) hL hle a
  rw [← Twist.graphWeight_eq, ← Twist.graphWeight_eq] at he
  refine le_of_mul_le_mul_left (he.trans ?_) (Twist.pinned_pos _
    (Twist.continuous_graphWeight x y J) (Twist.graphWeight_pos _ _ _) _)
  have ht' := mul_le_mul_of_nonneg_right (h a hs ht)
    (Twist.pinned_pos (S ∪ T) (Twist.continuous_graphWeight x y L) (Twist.graphWeight_pos _ _ _) a).le
  rw [mul_left_comm (pinned (S ∪ T) (graphWeight x y J) a) K, ← mul_assoc K]
  exact ht'

theorem outside_aligned (h : Current.BoundedTwist) :
    ∃ K : ℝ, 0 < K ∧ ∀ R : ℕ, 0 < R → ∀ o : ↥(volume R),
      Aligned (outside o) (region (volume R) (outer R)) (region (volume R) (seam R)) K := by
  obtain ⟨C, _, hc⟩ := uniformCross_inner_all h
  refine ⟨Real.exp (2*C), Real.exp_pos _, fun R hR o => ?_⟩
  have hcross : UniformCross (volume R) (seam R) (outer R) C := by
    refine uniformCross_exterior (by omega : 1 ≤ 8*R) (hc _ (by omega)) 0 _ _ _ ?_ ?_
    · intro x hx
      rw [sub_zero]
      exact (Finset.mem_sdiff.mp hx).1
    · intro x hx
      rw [sub_zero, show 4*(8*R) = 32*R by omega]
      exact (Finset.mem_sdiff.mp hx).2
  have hp := ((uniformCross_swap hcross).cost (outer_disjoint R)).pinBound o
    (Finset.Subset.refl _)
  have hh := pinBound_of_le (remainder_nonneg R) (remainder_le R) hp
  have ha := hh.aligned (region_disjoint (outer_disjoint R)) (remainder_nonneg R)
    (Real.exp_pos _).le
  rw [Aligned, mul_comm, mul_assoc]
  exact ha

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Pressure
end
