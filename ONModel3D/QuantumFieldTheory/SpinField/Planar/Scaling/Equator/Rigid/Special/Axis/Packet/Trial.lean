module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Packet.Analytic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Spectral.Action
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Half.Bound
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Ring

/-! The strip family obtained by logarithmic frequency dilation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Packet

open Filter MeasureTheory Complex Set Spectral
open scoped ContDiff Topology

variable {g : ℝ → ℝ} {q : ℝ} {z : ℂ}

open UniqueCFT.Modular.Borchers
open scoped Real

def trial (q : ℝ) (g : ℝ → ℝ) (z : ℂ) : Plane.H q :=
  Complex.exp (z * (q/2 : ℝ)) • vector q g (Complex.exp z)

theorem exp_up (hz : z ∈ strip) : 0 ≤ (Complex.exp z).im := by
  rw [exp_im]
  exact mul_nonneg (Real.exp_pos _).le (Real.sin_nonneg_of_nonneg_of_le_pi hz.1 hz.2)

theorem trial_diff (hq : 0 < q) (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g)
    (hp : tsupport g ⊆ Ioi 0) :
    DifferentiableOn ℂ (trial q g) UniqueCFT.Modular.Borchers.interior := by
  intro z hz
  have hi : 0 < (Complex.exp z).im := by
    rw [exp_im]
    exact mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi hz.1 hz.2)
  exact (((differentiableAt_id.mul_const (↑(q/2:ℝ) : ℂ)).cexp).smul
    ((vector_diff hq hg hc hp hi).comp z Complex.differentiableAt_exp)).differentiableWithinAt

theorem trial_continuous (hq : 0 < q) (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g)
    (hp : tsupport g ⊆ Ioi 0) : ContinuousOn (trial q g) strip := by
  intro z hz
  exact ((continuous_id.mul continuous_const).cexp.continuousWithinAt.tendsto).smul
    (vector_limit hq hg hc hp (exp_up hz) (Complex.exp_ne_zero _)
      ((show ∀ᶠ w in 𝓝[strip] z, w ∈ strip from self_mem_nhdsWithin).mono fun _ hw => exp_up hw)
      Complex.continuous_exp.continuousWithinAt.tendsto)

theorem dilate (hq : 0 < q) (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g)
    (hp : tsupport g ⊆ Ioi 0) (hi : 0 ≤ z.im) (hn : z ≠ 0)
    {a : ℝ} (ha : 0 < a) :
    dilation q a ha (vector q g z) = a^(q/2) • vector q g (a*z) := by
  have hw : 0 ≤ ((a:ℂ)*z).im := by simpa using mul_nonneg ha.le hi
  have ht : QuasiMeasurePreserving (fun x => a*x) (weight q) (weight q) :=
    ⟨by fun_prop,by rw [Spectral.scale q ha]; exact Measure.smul_absolutelyContinuous⟩
  apply Lp.ext
  filter_upwards [dilation_apply q a ha (vector q g z),
    ht.ae_eq_comp (vector_value hq hg hc hp hi hn),
    vector_value hq hg hc hp hw (mul_ne_zero (ofReal_ne_zero.mpr ha.ne') hn),
    Lp.coeFn_smul (a^(q/2)) (vector q g (a*z))] with x hx hy ht' hu
  simp only [Function.comp_apply] at hy
  rw [hx,hy,hu,Pi.smul_apply,ht',ofReal_mul,mul_left_comm z,mul_assoc]

theorem trial_norm (hq : 0 < q) (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g)
    (hp : tsupport g ⊆ Ioi 0) (hz : z ∈ strip) :
    ‖trial q g z‖ = ‖vector q g (Complex.exp (z.im*I))‖ := by
  have he : (z.im*I : ℂ) ∈ strip := by
    change 0 ≤ (z.im*I).im ∧ (z.im*I).im ≤ π
    simpa using (show 0 ≤ z.im ∧ z.im ≤ π from hz)
  have hx := dilate hq hg hc hp (exp_up he) (Complex.exp_ne_zero _) (Real.exp_pos z.re)
  rw [trial,norm_smul,Complex.norm_exp,mul_re,ofReal_re,ofReal_im,mul_zero,sub_zero,
    Real.exp_mul,← LinearIsometry.norm_map (dilation q (Real.exp z.re) (Real.exp_pos _))
      (vector q g (Complex.exp (z.im*I))),hx,norm_smul,Real.norm_of_nonneg (by positivity),
    ofReal_exp,← Complex.exp_add,re_add_im]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Packet
end
