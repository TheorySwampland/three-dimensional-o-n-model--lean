module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Barrier.Angle.Contract
import Mathlib.Tactic.Ring

/-! When the outer graph is extended, the transported reading can be
kept in the second moment of the shorter graph. The only adjustment is
a ratio of partition functions, controlled by the outer alignment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere.Barrier.Angle

open MeasureTheory StatisticalMechanics.PhaseDiagram StatisticalMechanics.LayerBridge
open Stress.Fixed.Gap.Pressure
open StatisticalMechanics.LayerBridge.Twist (pinned fixAngles given marginal)

variable {V : Type} [Fintype V] [DecidableEq V] {W A B D : Reading V}
    {S T U O P : Finset V} {k l : ℝ}

variable {F G E : Reading V}

def factor (W B E : Reading V) := mass (B*E) * mass W / (mass (W*E) * mass B)

omit [DecidableEq V] in
theorem factor_pos (hW : Ferro W) (hB : Ferro B) (hE : Ferro E) : 0 < factor W B E :=
  div_pos (mul_pos (hB.mul hE).mass_pos hW.mass_pos)
    (mul_pos (hW.mul hE).mass_pos hB.mass_pos)

private theorem balance (hW : Ferro W) (hB : Ferro B) (hE : Ferro E)
    (he : Supported T E) :
    factor W B E * (marginal T W 1 * marginal T (B*E) 1) =
      marginal T (W*E) 1 * marginal T B 1 := by
  have h₁ := hW.mass_pos
  have h₂ := hB.mass_pos
  have h₃ := (hW.mul hE).mass_pos
  have h₄ := (hB.mul hE).mass_pos
  simp only [factor,marginal,pin_mul T he]
  unfold mass at h₁ h₂ h₃ h₄ ⊢
  field_simp

theorem factor_le (hB : Ferro B) (hD : Ferro D) (hE : Ferro E)
    (hw : W = B*D) (hd : Supported O D) (he : Supported T E)
    (ht : Disjoint T O) (hk : 0 ≤ k) (ha : Aligned B T O k) :
    factor W B E ≤ k := by
  subst W
  have hW := hB.mul hD
  have hA := hB.mul hE
  have h₁ := Twist.marginal_pos T hW.continuous hW.pos 1
  have h₂ := Twist.marginal_pos T hA.continuous hA.pos 1
  have h₃ := Twist.marginal_pos T hB.continuous hB.pos 1
  have hr := joint_bound hA hD ht hd (aligned_comm
    (aligned_mul hB hE hk ht.symm he (aligned_comm ha))) 1
  apply le_of_mul_le_mul_right _ (mul_pos h₁ h₂)
  rw [balance hW hB hE he,mul_right_comm B D E,mul_comm (marginal T (B*D) 1),← mul_assoc]
  exact mul_le_mul hr (aligned_mono hB hD T) h₃.le (mul_nonneg hk h₂.le)

omit [DecidableEq V] in
private theorem weight (W F G E : Reading V) :
    Twist.average W (F * (G*E)) =
      (∫ z, (F*G) z * (W*E) z ∂XY.product V) / mass W := by
  have he (z : Angles V) : (F * (G*E)) z * W z = (F*G) z * (W*E) z := by
    simp only [Pi.mul_apply]
    ring
  simp only [Twist.average,he]
  rfl

theorem join (A : Reading V) (hW : Ferro W) (hB : Ferro B) (hE : Ferro E)
    (he : Supported T E) (hF : Continuous F) (hG : Continuous G)
    (hg : Supported T G) (hz : Twist.average (B*E) G = 0) :
    Twist.average (W*E) (F*G) =
      factor W B E * Twist.average (B*E) (transfer T W A B F * G) := by
  have h₁ := hW.mass_pos
  have h₂ := hB.mass_pos
  have h₃ := (hW.mul hE).mass_pos
  have h₄ := (hB.mul hE).mass_pos
  have hz' : Twist.average B (G*E) = 0 := by
    rw [Twist.average,div_eq_zero_iff] at hz
    have hh := hz.resolve_right h₄.ne'
    have ht (z : Angles V) : (G*E) z * B z = G z * (B*E) z := by
      simp only [Pi.mul_apply]
      ring
    simp only [Twist.average,ht,hh,zero_div]
  have hs := dual A hW hB hF (hG.mul hE.continuous) (product hg he)
  rw [hz',mul_zero,sub_zero,weight,weight] at hs
  rw [Twist.average,Twist.average,factor]
  unfold mass at h₁ h₂ h₃ h₄ hs ⊢
  field_simp at hs ⊢
  exact hs.symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere.Barrier.Angle
end
