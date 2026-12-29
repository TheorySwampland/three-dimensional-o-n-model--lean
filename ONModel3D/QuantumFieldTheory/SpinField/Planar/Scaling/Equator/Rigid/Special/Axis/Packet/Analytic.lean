module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Packet.Vector
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Calculus.MeanValue

/-! Differentiability on the open half-plane in the reference norm. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Packet

open Filter MeasureTheory Complex Set Spectral
open scoped ContDiff Topology

variable {g : ℝ → ℝ} {q : ℝ} {z : ℂ}

theorem vector_diff (hq : 0 < q) (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g)
    (hp : tsupport g ⊆ Ioi 0) (hi : 0 < z.im) :
    DifferentiableAt ℂ (vector q g) z := by
  have hr := half_pos hi
  have hz := half_le_self hi.le
  obtain ⟨B,hB,hb⟩ := major hq hg hc hp hr
  have hn {w : ℂ} (hw : z.im/2 ≤ w.im) : w ≠ 0 :=
    norm_pos_iff.mp (hr.trans_le (hw.trans (im_le_norm _)))
  have hd {w : ℂ} (hw : z.im/2 ≤ w.im) (x : ℝ) (hx : 0 < x) :
      ‖tangent g w x‖ ≤ B x :=
    (hb _ (hr.le.trans hw) (hw.trans (im_le_norm _)) x hx).2
  have hm := hB.of_le (tangent_continuous hg.continuous hc z).aestronglyMeasurable
    ((positive q).mono fun x hx => (hd hz x hx).trans (Real.le_norm_self _))
  have hu : ∀ᶠ w : ℂ in 𝓝[≠] z, z.im/2 < w.im :=
    (continuous_im.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually_const_lt
      (half_lt_self hi)
  suffices HasDerivAt (vector q g) (hm.toLp _) z from this.differentiableAt
  rw [hasDerivAt_iff_tendsto_slope]
  refine Plane.tendsto (f := fun w x => _root_.slope (fun y => value g (y*x)) z w)
    ?_ hm.coeFn_toLp (hB.add hB).integrable_sq ?_ ?_
  · filter_upwards [hu] with w hw
    rw [slope_def_module]
    have hx := (Lp.coeFn_sub ..).trans
      ((vector_value hq hg hc hp (hr.le.trans hw.le) (hn hw.le)).sub
        (vector_value hq hg hc hp hi.le (hn hz)))
    filter_upwards [Lp.coeFn_smul (w-z)⁻¹ (vector q g w - vector q g z),hx] with x h₁ h₂
    rw [h₁,Pi.smul_apply,h₂,Pi.sub_apply,slope_def_module]
  · filter_upwards [hu,self_mem_nhdsWithin] with w hw hne
    filter_upwards [positive q] with x hx
    refine pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le ..).trans
      (add_le_add ?_ (hd hz x hx))) 2
    rw [slope_def_field,norm_div,div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hne))]
    exact Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun y _ => (tangent_deriv hg.continuous hc y x).hasDerivWithinAt)
      (fun _ hy => hd hy x hx) (convex_halfSpace_im_ge (z.im/2)) hz hw.le
  exact .of_forall fun x => (tangent_deriv hg.continuous hc z x).tendsto_slope

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Packet
