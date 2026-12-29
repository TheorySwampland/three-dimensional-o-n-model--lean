module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Barrier.Angle.Transfer
import Mathlib.Tactic.Ring

/-! Contraction in the second moment of the cut law. The two sides
are independent before inserting the interface interaction. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere.Barrier.Angle

open MeasureTheory StatisticalMechanics.PhaseDiagram StatisticalMechanics.LayerBridge
open Stress.Fixed.Gap.Pressure
open StatisticalMechanics.LayerBridge.Twist (pinned fixAngles given marginal)

variable {V : Type} [Fintype V] [DecidableEq V] {W A B D : Reading V}
    {S T U O P : Finset V} {k l : ℝ}

variable {F G : Reading V}

omit [DecidableEq V] in
theorem square_nonneg (hA : Ferro A) (F : Reading V) :
    0 ≤ Twist.average A (F*F) :=
  div_nonneg (integral_nonneg fun z => mul_nonneg (mul_self_nonneg (F z)) (hA.pos z).le)
    hA.mass_pos.le

theorem independent (hd : Disjoint O P) (hA : Ferro A) (hB : Ferro B)
    (ha : Supported O A) (hb : Supported P B)
    (hF : Continuous F) (hG : Continuous G) (hf : Supported O F) (hg : Supported P G) :
    Twist.average (A*B) (F*G) = Twist.average A F * Twist.average B G := by
  have he (z : Angles V) : (F*G) z * (A*B) z = (F*A) z * (G*B) z :=
    mul_mul_mul_comm ..
  rw [Twist.average,Twist.average,Twist.average,div_mul_div_comm,
    ← Twist.integral_independent hd (hF.fun_mul hA.continuous) (hG.fun_mul hB.continuous)
      (product hf ha) (product hg hb),
    ← Twist.integral_independent hd hA.continuous hB.continuous ha hb]
  simp only [he]
  rfl

theorem contract (hd : Disjoint O P) (hW : Ferro W) (hA : Ferro A) (hB : Ferro B)
    (ha : Supported O A) (hb : Supported P B)
    (hS : S ⊆ O) (hT : T ⊆ P) (hk : 1 < k)
    (hc : ∀ z, marginal (S ∪ T) W z ≤ k * marginal (S ∪ T) (A*B) z)
    (hF : Continuous F) (hf : Supported S F) :
    Twist.average B (transfer T W A B F * transfer T W A B F) ≤
      (k-1) * Twist.average A (F*F) := by
  let L := transfer T W A B F
  have hl := supported_transfer T W A B F
  have hL := continuous_transfer T A hW hB hF
  have hu := product (hf.mono (show S ⊆ S ∪ T from Finset.subset_union_left))
    (hl.mono Finset.subset_union_right)
  have he := change_sq hW (hA.mul hB) hk hc (hF.mul hL) hu
  have hp : (F * L) * (F * L) = (F*F)*(L*L) := mul_mul_mul_comm ..
  have hf' := hf.mono hS
  have hl' := hl.mono hT
  rw [independent hd hA hB ha hb hF hL hf' hl',
    ← dual A hW hB hF hL hl,hp,
    independent hd hA hB ha hb (hF.mul hF) (hL.mul hL)
      (product hf' hf') (product hl' hl'),← mul_assoc,pow_two] at he
  rcases (square_nonneg hB L).eq_or_lt with hz | hz
  · exact hz.symm.le.trans (mul_nonneg (sub_nonneg.mpr hk.le) (square_nonneg hA _))
  · exact le_of_mul_le_mul_right he hz

theorem bridge {I J : Finset V} (hd : Disjoint O P)
    (hA : Ferro A) (hB : Ferro B) (hD : Ferro D)
    (ha : Supported O A) (hb : Supported P B) (hd' : Supported (I ∪ J) D)
    (hS : S ⊆ O) (hT : T ⊆ P) (hI : I ⊆ O) (hJ : J ⊆ P)
    (hi : Disjoint (S ∪ T) (I ∪ J)) (hk : 1 < k)
    (hp : Aligned A S I k) (hq : Aligned B T J k) (hF : Continuous F)
    (hf : Supported S F) :
    let L := transfer T (A*B*D) A B F
    Twist.average B (L*L) ≤ (k*k-1) * Twist.average A (F*F) := by
  have hk' : 1 < k*k := one_lt_mul_of_lt_of_le hk hk.le
  exact contract hd ((hA.mul hB).mul hD) hA hB ha hb hS hT hk'
    (joint_bound (hA.mul hB) hD hi hd'
      (aligned_product hd hA hB ha hb hS hT hI hJ hp hq)) hF hf

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere.Barrier.Angle
