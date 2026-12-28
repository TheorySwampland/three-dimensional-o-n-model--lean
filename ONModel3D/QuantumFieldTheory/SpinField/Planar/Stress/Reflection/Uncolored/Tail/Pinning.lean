module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Uncolored.Tail.Plane
public import ONModel3D.StatisticalMechanics.LayerBridge.Twist.Orthogonal
public import ONModel3D.StatisticalMechanics.LayerBridge.Twist.Slice
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Magnetic.Spin

/-!
# Fixed signs and antipodal pins

A simultaneous reversal converts the sign convention to the positive
reference angle of the pinning comparison. Sites outside the retained
graph contribute no incident interaction.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Uncolored.Tail

open Critical.AxialComparison StatisticalMechanics StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.LayerBridge.Twist MeasureTheory Filter
open NonGaussian.Residence (re_point)
open NonGaussian.Harmonic.Magnetic (im_point)
open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin (sign)
open scoped unitInterval

variable {V E : Type} [Fintype E] [DecidableEq V]
  {x y : E → V} {K : E → ℝ} {M S T : Finset V}

theorem planarWeight_pin (hms : Disjoint M S) (hmt : Disjoint M T)
    (he : ∀ e, K e ≠ 0 → x e ∈ M ∪ S ∪ T ∧ y e ∈ M ∪ S ∪ T)
    (τ : V → Bool) (a : V → Circle)
    (ha : ∀ i ∈ S ∪ T, XY.re (a i) = sign (τ i) ∧ XY.im (a i) = 0) (η : V → Spin 2) :
    planarWeight x y K (pinnedCoords M τ (planarCoords η)) =
      graphWeight x y K (fixAngles (S ∪ T) a (XY.points V η)) := by
  let z := fixAngles (S ∪ T) a (XY.points V η)
  let p := pinnedCoords M τ (planarCoords η)
  have hv (i) (hi : i ∈ M ∪ S ∪ T) : XY.re (z i) = p.1 i ∧ XY.im (z i) = p.2 i := by
    rw [Finset.union_assoc] at hi
    rcases Finset.mem_union.mp hi with hm | ht
    · have hn := Finset.disjoint_left.mp (Finset.disjoint_union_right.mpr ⟨hms, hmt⟩) hm
      simp only [z, fixAngles, p, pinnedCoords, ite_eq_right hn, ite_eq_left hm]
      exact ⟨re_point (η i), im_point (η i)⟩
    · have hn := Finset.disjoint_left.mp (Finset.disjoint_union_right.mpr ⟨hms, hmt⟩).symm ht
      simp only [z, fixAngles, p, pinnedCoords, ite_eq_right hn, ite_eq_left ht]
      exact ha i ht
  rw [planarWeight, graphWeight]
  apply congrArg Real.exp
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases hk : K e = 0
  · rw [hk, zero_mul, zero_mul]
  obtain ⟨hi, hj⟩ := he e hk
  change K e * (p.1 (x e) * p.1 (y e) + p.2 (x e) * p.2 (y e)) =
    K e * XY.re (z (x e) / z (y e))
  rw [XY.real_div, (hv _ hi).1, (hv _ hi).2, (hv _ hj).1, (hv _ hj).2]

variable [Fintype V]

theorem profile_pin (hms : Disjoint M S) (hmt : Disjoint M T)
    (he : ∀ e, K e ≠ 0 → x e ∈ M ∪ S ∪ T ∧ y e ∈ M ∪ S ∪ T)
    (τ : V → Bool) (a : V → Circle)
    (ha : ∀ i ∈ S ∪ T, XY.re (a i) = sign (!(τ i)) ∧ XY.im (a i) = 0) :
    (∫ u, profile x y K K M 1 τ u ∂Measure.pi fun _ => amplitudePrior) =
      signCount V * pinned (S ∪ T) (graphWeight x y K) a := by
  have hp : profile x y K K M 1 τ = profile x y K K M 1 (fun i => !(τ i)) := by
    funext u
    rw [profile, profile, pinZ_neg]
  rw [hp, integral_profile, pinned, ← (XY.points_preserving V).integral_comp
    (XY.points V).measurableEmbedding]
  exact congrArg (signCount V * ·) (integral_congr_ae
    (.of_forall (planarWeight_pin hms hmt he _ a ha)))

theorem profile_joint_aligned (hms : Disjoint M S) (hmt : Disjoint M T)
    (he : ∀ e, K e ≠ 0 → x e ∈ M ∪ S ∪ T ∧ y e ∈ M ∪ S ∪ T) :
    (∫ u, profile x y K K M 1 (fun _ => false) u ∂Measure.pi fun _ => amplitudePrior) =
      signCount V * joint S T (graphWeight x y K) 1 1 := by
  rw [joint_one]
  exact profile_pin hms hmt he _ _ (fun _ _ => by simp [XY.re, XY.im, sign])

theorem profile_joint_opposite (hms : Disjoint M S) (hmt : Disjoint M T) (hst : Disjoint S T)
    (he : ∀ e, K e ≠ 0 → x e ∈ M ∪ S ∪ T ∧ y e ∈ M ∪ S ∪ T) :
    (∫ u, profile x y K K M 1 (fun i => decide (i ∈ T)) u ∂Measure.pi fun _ => amplitudePrior) =
      signCount V * joint S T (graphWeight x y K) 1 (fun _ => -1) := by
  rw [joint]
  refine profile_pin hms hmt he _ _ fun i hi => ?_
  rcases Finset.mem_union.mp hi with hs | ht
  · simp [fixAngles, hs, Finset.disjoint_left.mp hst hs, XY.re, XY.im, sign]
  · simp [fixAngles, ht, Finset.disjoint_left.mp hst.symm ht, XY.re, XY.im, sign]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Uncolored.Tail
end
