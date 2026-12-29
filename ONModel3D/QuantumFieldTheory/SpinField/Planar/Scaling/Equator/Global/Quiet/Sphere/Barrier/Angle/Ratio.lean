module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Pressure.Ratio
public import ONModel3D.StatisticalMechanics.LayerBridge.Twist.Bounds
import ONModel3D.StatisticalMechanics.LayerBridge.Twist.Shield

/-! Adding a ferromagnetic interaction increases the aligned marginal
and maximizes the ratio there. All the comparisons refer to the
same underlying Haar law, including at arbitrary fixed angles. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere.Barrier.Angle

open MeasureTheory StatisticalMechanics.PhaseDiagram StatisticalMechanics.LayerBridge
open Stress.Fixed.Gap.Pressure
open StatisticalMechanics.LayerBridge.Twist (pinned fixAngles given marginal)

variable {V : Type} [Fintype V] [DecidableEq V] {W A B D : Reading V}
    {S T U O P : Finset V} {k l : ℝ}

omit [DecidableEq V] [Fintype V] in
private theorem increase (hA : Ferro A) (hB : Ferro B) :
    ∃ (E : Type) (_ : Fintype E) (q : E → XY.Charge V) (J L : E → ℝ),
      0 ≤ J ∧ J ≤ L ∧ A = XY.angleWeight q J 1 ∧ A * B = XY.angleWeight q L 1 := by
  cases hA with
  | @charges E _ q J hJ =>
    cases hB with
    | @charges I _ p K hK =>
      refine ⟨E ⊕ I,inferInstance,Sum.elim q p,Sum.elim J 0,Sum.elim J K,?_,?_,?_,?_⟩
      · rintro (i | i)
        · exact hJ i
        · exact le_rfl
      · rintro (i | i)
        · exact le_rfl
        · exact hK i
      · funext z
        simp [XY.angleWeight,Fintype.sum_sum_type]
      · funext z
        simp [XY.angleWeight,Fintype.sum_sum_type,Real.exp_add]

theorem aligned_mono (hA : Ferro A) (hB : Ferro B) (S : Finset V) :
    marginal S A 1 ≤ marginal S (A*B) 1 := by
  obtain ⟨_,_,q,J,L,hJ,hL,ha,hb⟩ := increase hA hB
  rw [hb,ha]
  exact Twist.marginal_one_le S q hJ hL

theorem ratio (hA : Ferro A) (hB : Ferro B) (S : Finset V) (a : Angles V) :
    marginal S (A*B) a * marginal S A 1 ≤ marginal S (A*B) 1 * marginal S A a := by
  obtain ⟨_,_,q,J,L,hJ,hL,ha,hb⟩ := increase hA hB
  rw [hb,ha]
  exact Twist.marginal_ratio S q hJ hL a

theorem aligned_iff (hA : Ferro A) :
    Aligned A S T k ↔ given S T A 1 1 ≤ k * marginal S A 1 := by
  rw [given,Twist.joint_one,marginal,← mul_div_assoc,
    div_le_div_iff₀ (Twist.pinned_pos _ hA.continuous hA.pos _)
      (Twist.total_pos hA.continuous hA.pos)]
  rfl

theorem pin_mul (S : Finset V) (hB : Supported S B) (a : Angles V) :
    pinned S (A*B) a = pinned S A a * B a := by
  rw [pinned,pinned,← integral_mul_const]
  refine integral_congr_ae (.of_forall fun z => ?_)
  exact congrArg (fun t => A (fixAngles S a z) * t)
    (hB (fixAngles S a z) a (fun _ hi => ite_eq_left hi))

theorem given_mul {A : Reading V} (hB : Ferro B) (hT : Supported T B)
    (a b : Angles V) (hd : Disjoint S T) :
    given S T (A*B) a b = given S T A a b := by
  have he : B (fixAngles S a b) = B b :=
    hT _ _ fun _ hi => ite_eq_right (Finset.disjoint_left.mp hd.symm hi)
  rw [given,Twist.joint,pin_mul _ (hT.mono Finset.subset_union_right),he,
    pin_mul _ hT,mul_div_mul_right _ _ (hB.pos b).ne']
  rfl

theorem aligned_mul (hA : Ferro A) (hB : Ferro B) (hk : 0 ≤ k)
    (hd : Disjoint S T) (hT : Supported T B) (ha : Aligned A S T k) :
    Aligned (A*B) S T k := by
  rw [aligned_iff (hA.mul hB),given_mul hB hT 1 1 hd]
  exact ((aligned_iff hA).mp ha).trans (mul_le_mul_of_nonneg_left (aligned_mono hA hB S) hk)

theorem joint_bound (hA : Ferro A) (hB : Ferro B) (hd : Disjoint S T)
    (hT : Supported T B) (ha : Aligned A S T k) (a : Angles V) :
    marginal S (A*B) a ≤ k * marginal S A a := by
  have hm : marginal S (A*B) 1 ≤ k * marginal S A 1 := by
    refine Twist.marginal_le_of_given hd (hA.mul hB).continuous (hA.mul hB).pos _ fun b => ?_
    rw [given_mul hB hT 1 b hd]
    refine le_trans ?_ ((aligned_iff hA).mp ha)
    cases hA
    exact Twist.given_max hd _ (by assumption) 1 b
  apply le_of_mul_le_mul_right _ (Twist.marginal_pos S hA.continuous hA.pos 1)
  refine (ratio hA hB S a).trans ?_
  rw [mul_right_comm k]
  exact mul_le_mul_of_nonneg_right hm (Twist.marginal_pos S hA.continuous hA.pos a).le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere.Barrier.Angle
