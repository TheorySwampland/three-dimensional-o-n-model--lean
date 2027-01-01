module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Assembly.Mesh
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Hinge.Width
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Hinge.Sweep
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The reference for a straight triple is based at the pole.
Its angle is exactly the input radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Assembly

open Set Real
open Latitude (belt widths)

def Straight :=
  ∀ {θ d β w l : ℝ}, θ ∈ belt → d ∈ Icc (β/8) β → 0 < β →
    0 < l → l ≤ 1/10000000000 → Fits β w l →
    Fan.Joint cost θ w l (Hinge.circle θ)
      (fun r => arm (θ,r) d π) (fun r => arm (θ,r) d 0)

set_option maxHeartbeats 650000 in
theorem hinges_of (hg : Straight) : Hinges := by
  intro h k j w hv _
  refine ⟨Hinge.circle,?_,?_⟩
  · intro θ ht
    let β := scale h j
    let d := span θ h (j+1)
    have hl : β ≤ 1/1000 :=
      (div_le_self hv.span.1.le (show 1 ≤ (2:ℝ)^j from one_le_pow₀ (by norm_num))).trans hv.span.2
    have hp : 0 < β := div_pos hv.span.1 (by positivity)
    have hd : d ∈ Icc (β/8) β := by
      have hh := span_size ht hv.span j
      rw [show d = span θ h j/2 from span_half ..]
      unfold β scale
      rw [show h/(2:ℝ)^j/8 = h/(4*(2:ℝ)^j)/2 by ring]
      exact ⟨div_le_div_of_nonneg_right hh.1 two_pos.le,
        (div_le_div_of_nonneg_right hh.2 two_pos.le).trans_eq (by ring)⟩
    have hw : d ∈ Ioc (0:ℝ) (1/1000) := ⟨by linarith only [hd.1,hp],hd.2.trans hl⟩
    have hc : clearance j ≤ 1/10000000000 :=
      div_le_self (by norm_num) (one_le_pow₀ (by norm_num))

    have hq : 0 < clearance j := by unfold clearance; positivity
    have he := Hinge.circle_wide ht
    exact ⟨by norm_num [cost],ht,⟨hp,hv.fits.lower⟩,hv.fits.upper,
      hc.trans (by norm_num),Hinge.sweep ht hw hd.2 le_rfl,
      hg ht hd hp hq hc hv.fits,fun _ hr => ⟨he.small _ hr,(he.size _ hr).2⟩⟩
  intro θ ht
  exact ⟨Hinge.circle_wide ht,fun _ hr => by rw [Hinge.circle_angle ht hr]; norm_num⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Assembly
end
