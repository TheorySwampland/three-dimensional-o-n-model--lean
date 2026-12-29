module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Barrier.Angle.Ratio
import ONModel3D.StatisticalMechanics.LayerBridge.Twist.Shield
import Mathlib.Tactic.Ring

/-! Pinning laws on disjoint portions of the free graph. The two
sides can have different terminal sets and each may carry additional
positive interactions supported at its own terminal. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere.Barrier.Angle

open MeasureTheory StatisticalMechanics.PhaseDiagram StatisticalMechanics.LayerBridge
open Stress.Fixed.Gap.Pressure
open StatisticalMechanics.LayerBridge.Twist (pinned fixAngles given marginal)

variable {V : Type} [Fintype V] [DecidableEq V] {W A B D : Reading V}
    {S T U O P : Finset V} {k l : ℝ}

theorem pinned_restrict (hA : Supported O A) (hS : S ⊆ U)
    (he : ∀ i ∈ U, i ∈ O → i ∈ S) (a : Angles V) :
    pinned U A a = pinned S A a := by
  refine integral_congr_ae (.of_forall fun z => hA _ _ fun i hi => ?_)
  by_cases hx : i ∈ S
  · simp only [fixAngles,ite_eq_left hx,ite_eq_left (hS hx)]
  · have hu : i ∉ U := fun h => hx (he _ h hi)
    simp only [fixAngles,ite_eq_right hx,ite_eq_right hu]

theorem aligned_extend (hA : Supported O A) (hS : S ⊆ U)
    (he : ∀ i ∈ U, i ∈ O → i ∈ S) (hp : Aligned A S T k) :
    Aligned A U T k := by
  have hs : S ∪ T ⊆ U ∪ T := Finset.union_subset_union hS (Finset.Subset.refl _)
  have hu (i : V) (hi : i ∈ U ∪ T) (ho : i ∈ O) : i ∈ S ∪ T :=
    Finset.mem_union.mpr ((Finset.mem_union.mp hi).imp_left fun h => he i h ho)
  rw [Aligned,pinned_restrict hA hs hu,pinned_restrict hA hS he]
  exact hp

theorem aligned_comm (ha : Aligned A S T k) : Aligned A T S k := by
  rw [Aligned,Finset.union_comm,mul_right_comm k]
  exact ha

theorem pinned_split (hd : Disjoint O P) (hA : Continuous A) (hB : Continuous B)
    (ha : Supported O A) (hb : Supported P B) (hS : S ⊆ O) (hT : T ⊆ P)
    (a : Angles V) :
    pinned (S ∪ T) (A*B) a = pinned S A a * pinned T B a := by
  have h : pinned (S ∪ T) (A*B) a = pinned (S ∪ T) A a * pinned (S ∪ T) B a := by
    have h' := Twist.pinned_split (W := A*B) (O := O) (T := ∅) (Finset.empty_subset (S ∪ T))
      hA hB (fun _ => rfl) (fun z w he => ha z w (fun i hi => he i
        (Finset.mem_union_left _ hi))) (fun z w he => hb z w (fun i hi =>
        he i (Finset.disjoint_left.mp hd.symm hi))) a
    exact h'
  have hs (i : V) (hi : i ∈ S ∪ T) (ho : i ∈ O) : i ∈ S :=
    (Finset.mem_union.mp hi).resolve_right fun ht => Finset.disjoint_left.mp hd ho (hT ht)
  have ht (i : V) (hi : i ∈ S ∪ T) (hp : i ∈ P) : i ∈ T :=
    (Finset.mem_union.mp hi).resolve_left fun hs => Finset.disjoint_left.mp hd (hS hs) hp
  rw [h,pinned_restrict ha Finset.subset_union_left hs,
    pinned_restrict hb Finset.subset_union_right ht]

theorem marginal_split (hd : Disjoint O P) (hA : Continuous A) (hB : Continuous B)
    (ha : Supported O A) (hb : Supported P B) (hS : S ⊆ O) (hT : T ⊆ P)
    (a : Angles V) :
    marginal (S ∪ T) (A*B) a = marginal S A a * marginal T B a := by
  simp only [marginal,pinned_split hd hA hB ha hb hS hT,Pi.mul_apply]
  rw [Twist.integral_independent hd hA hB ha hb,div_mul_div_comm]

theorem aligned_product {D E : Finset V} (hd : Disjoint O P) (hA : Ferro A) (hB : Ferro B)
    (ha : Supported O A) (hb : Supported P B) (hS : S ⊆ O) (hT : T ⊆ P)
    (hD : D ⊆ O) (hE : E ⊆ P) (hp : Aligned A S D k) (hq : Aligned B T E l) :
    Aligned (A*B) (S ∪ T) (D ∪ E) (k*l) := by
  have hw : S ∪ T ∪ (D ∪ E) = S ∪ D ∪ (T ∪ E) := by
    rw [Finset.union_assoc,← Finset.union_assoc T D E,Finset.union_comm T D,
      Finset.union_assoc D T E,← Finset.union_assoc]
  rw [Aligned,hw,pinned_split hd hA.continuous hB.continuous ha hb
    (Finset.union_subset hS hD) (Finset.union_subset hT hE),
    pinned_split hd hA.continuous hB.continuous ha hb hS hT,
    pinned_split hd hA.continuous hB.continuous ha hb hD hE]
  simp only [Pi.mul_apply]
  rw [Twist.integral_independent hd hA.continuous hB.continuous ha hb]
  have h₁ := mul_pos (Twist.pinned_pos (S ∪ D) hA.continuous hA.pos 1) hA.mass_pos
  have h₂ := mul_pos (Twist.pinned_pos (T ∪ E) hB.continuous hB.pos 1) hB.mass_pos
  unfold Aligned at hp hq
  rw [mul_mul_mul_comm (pinned (S ∪ D) A 1)]
  refine (mul_le_mul hp hq h₂.le (h₁.le.trans hp)).trans_eq ?_
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere.Barrier.Angle
