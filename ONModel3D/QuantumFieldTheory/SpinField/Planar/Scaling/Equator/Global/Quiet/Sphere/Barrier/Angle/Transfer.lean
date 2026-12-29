module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Barrier.Angle.Density
import Mathlib.Tactic.Ring

/-! Transfer a signed reading across a cut, using the outer marginal of
the cut law for normalization. The outer interactions factor out, so
the transferred reading depends only on the outer boundary. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere.Barrier.Angle

open MeasureTheory StatisticalMechanics.PhaseDiagram StatisticalMechanics.LayerBridge
open Stress.Fixed.Gap.Pressure
open StatisticalMechanics.LayerBridge.Twist (pinned fixAngles given marginal)

variable {V : Type} [Fintype V] [DecidableEq V] {W A B D : Reading V}
    {S T U O P : Finset V} {k l : ℝ}

variable {F G : Reading V}

def transfer (T : Finset V) (W A B F : Reading V) : Reading V :=
  fun z => pinned T (F*W) z / pinned T B z * (mass B / mass W) - Twist.average A F

theorem continuous_transfer (T : Finset V) (A : Reading V)
    (hW : Ferro W) (hB : Ferro B) (hF : Continuous F) :
    Continuous (transfer T W A B F) :=
  (((Twist.continuous_pinned T (hF.mul hW.continuous)).div
    (Twist.continuous_pinned T hB.continuous)
    (fun z => (Twist.pinned_pos T hB.continuous hB.pos z).ne')).mul
    continuous_const).sub continuous_const

theorem supported_transfer (T : Finset V) (W A B F : Reading V) :
    Supported T (transfer T W A B F) := by
  intro x y h
  rw [transfer, transfer,Twist.pinned_congr T (F*W) h,Twist.pinned_congr T B h]

theorem boundary {C E : Reading V} (hE : Ferro E) (he : Supported T E)
    (hw : W = D*E) (hb : B = C*E) (hf : Supported O F)
    (hd : Supported O D) (hc : Supported O C) (hu : U ⊆ T)
    (ho : ∀ i ∈ T, i ∈ O → i ∈ U) : Supported U (transfer T W A B F) := by
  have hx (z : Angles V) : pinned T (F*W) z / pinned T B z =
      pinned U (F*D) z / pinned U C z := by
    rw [hw,hb,← mul_assoc,pin_mul T he,pin_mul T he,mul_div_mul_right _ _ (hE.pos z).ne',
      pinned_restrict (product hf hd) hu ho,pinned_restrict hc hu ho]
  intro x y hy
  rw [transfer,transfer,hx,hx,Twist.pinned_congr U (F*D) hy,Twist.pinned_congr U C hy]

theorem dual (A : Reading V) (hW : Ferro W) (hB : Ferro B) (hF : Continuous F)
    (hG : Continuous G) (hg : Supported T G) :
    Twist.average B (transfer T W A B F * G) =
      Twist.average W (F * G) - Twist.average A F * Twist.average B G := by
  rw [← Twist.integral_marginal hB.continuous ((continuous_transfer T A hW hB hF).mul hG)
    (product (supported_transfer T W A B F) hg)]
  have he (z : Angles V) : (transfer T W A B F * G) z * marginal T B z =
      (G z * pinned T (F*W) z) / mass W - Twist.average A F * (G z * marginal T B z) := by
    simp only [Pi.mul_apply,transfer,marginal]
    have hp := Twist.pinned_pos T hB.continuous hB.pos z
    have hm := hB.mass_pos
    have hn := hW.mass_pos
    change _ * _ * (_ / mass B) = _ - _ * (_ * (_ / mass B))
    field_simp
  have hi := (hG.fun_mul (Twist.continuous_pinned T (hF.mul hW.continuous))).div_const (mass W)
  have hj := (hG.fun_mul (Twist.continuous_marginal T hB.continuous)).const_mul (Twist.average A F)
  simp only [he]
  rw [integral_sub (hi.integrable_of_hasCompactSupport (.of_compactSpace _))
    (hj.integrable_of_hasCompactSupport (.of_compactSpace _)),
    integral_const_mul,Twist.integral_marginal hB.continuous hG hg,integral_div,
    Twist.integral_pinned T (hF.mul hW.continuous) hG hg]
  have he' (z : Angles V) : G z * (F * W) z = (F * G) z * W z := by
    simp only [Pi.mul_apply]
    ring
  simp only [he']
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere.Barrier.Angle
end
