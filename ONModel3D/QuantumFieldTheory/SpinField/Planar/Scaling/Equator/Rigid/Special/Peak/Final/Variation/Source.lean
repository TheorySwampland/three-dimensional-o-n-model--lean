module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Variation.Path
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Mixed derivatives of the true source agree with the affine tangent.
The derivative of the scaling unit contributes the optical drift. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Variation

open Filter Real Set Stress.Fixed NonGaussian
open Equator.Quiet.Profile (gain codim)
open Equator.Quiet.Profile.Insertion (Frame)
open Equator.Quiet.Profile.Transport
open Source.Expansion (affine)
open Source.Insertion (Curve Tangent driveTest drive drift)
open QFTInfra.Foundation (Point)
open scoped Topology

variable {F : Frame} {a : Velocity} {ω b W f g : Point 2 → ℝ}
    {u v p q : ℝ → Point 2 → ℝ}

open Along (factor kappa change)

theorem smooth_source (hν : IsFreeBoundaryState betaChi F.ν) (hW : ContDiff ℝ 1 W)
    (ho : ContDiff ℝ 1 ω) : ContDiff ℝ 1 (F.source W ω) := by
  have hf : ContDiff ℝ 1 (fun r => gain F.ν F.t (exp r)) := by
    have hs := Equator.Quiet.Profile.smooth_contDiff hν Equator.Quiet.Profile.bump_smooth
      Equator.Quiet.Profile.bump_compact
    simp only [Source.Insertion.gain_in_log]
    have ht : ContDiff ℝ 1 (fun r => Equator.Quiet.Profile.smooth F.ν
        Equator.Quiet.Profile.bump (F.t+r)) :=
      (hs.of_le (by simp)).comp (contDiff_const.add contDiff_id)
    exact ((contDiff_const.mul contDiff_id).neg.add
      ((contDiff_const.sub ht).div_const 2)).exp
  exact hW.mul (hf.comp ho)

theorem smooth_drive (hν : IsFreeBoundaryState betaChi F.ν) (hf : ContDiff ℝ 1 f)
    (ho : ContDiff ℝ 1 ω) (hb : ContDiff ℝ 1 b) :
    ContDiff ℝ 1 (driveTest F f ω b) :=
  ((((optical_smooth hν).of_le (by simp) : ContDiff ℝ 1 _).comp
    ((contDiff_const (c := F.t)).add ho)).neg.mul hf).mul hb

theorem source_velocity (hν : IsFreeBoundaryState betaChi F.ν)
    (hW : ContDiff ℝ 1 W) (ho : ContDiff ℝ 1 ω) (a : Velocity) (x : Point 2) :
    transport a (F.source W ω) x =
      transport a W x * gain F.ν F.t (exp (ω x)) -
        codim F.ν (F.t+ω x) * F.source W ω x * transport a ω x := by
  have h₁ := (Source.Insertion.gain_hasDerivAt_exp hν F.t (ω x)).comp_hasFDerivAt
    x (ho.differentiable one_ne_zero x).hasFDerivAt
  have h₂ := (hW.differentiable one_ne_zero x).hasFDerivAt.mul h₁
  have he : fderiv ℝ (F.source W ω) x = _ := h₂.fderiv
  rw [transport,he]
  simp only [transport,Frame.source,Function.comp_apply,_root_.add_apply,_root_.smul_apply,
    smul_eq_mul]
  ring

theorem drive_velocity (hν : IsFreeBoundaryState betaChi F.ν)
    (hf : ContDiff ℝ 1 f) (ho : ContDiff ℝ 1 ω) (hb : ContDiff ℝ 1 b)
    (a : Velocity) (x : Point 2) :
    transport a (driveTest F f ω b) x =
      -(Source.Insertion.drift F.ν (F.t+ω x) * transport a ω x * f x * b x +
        codim F.ν (F.t+ω x) * transport a f x * b x +
        codim F.ν (F.t+ω x) * f x * transport a b x) := by
  have h₁ := (Source.Insertion.codim_hasDerivAt hν (F.t+ω x)).comp_hasFDerivAt
    x ((ho.differentiable one_ne_zero x).hasFDerivAt.const_add F.t)
  have h₂ := (h₁.neg.mul (hf.differentiable one_ne_zero x).hasFDerivAt).mul
    (hb.differentiable one_ne_zero x).hasFDerivAt
  have he : fderiv ℝ (driveTest F f ω b) x = _ := h₂.fderiv
  rw [transport,he]
  simp only [transport,Function.comp_apply,Pi.mul_apply,Pi.neg_apply,
    _root_.add_apply,_root_.smul_apply,_root_.neg_apply,smul_eq_mul]
  ring

theorem sourcePath (hν : IsFreeBoundaryState betaChi F.ν) (hW : ContDiff ℝ 1 W)
    (hK : HasCompactSupport W) (ho : ContDiff ℝ 1 ω) (hb : ContDiff ℝ 1 b) :
    Path (fun t => F.source W (affine ω b t))
      (fun t => driveTest F (F.source W (affine ω b t)) (affine ω b t) b) := by
  have hy := Source.Insertion.source_curve hν hW.continuous hK ho.continuous hb.continuous
  refine ⟨hy,fun a => ?_⟩
  have hc := Along.amplitude hν ho.continuous hb.continuous
  have hk := Along.optical hν ho.continuous hb.continuous
  have hl := Along.line (transport_continuous a ho) (transport_continuous a hb)
  have hu := (hc.const_mul (transport_continuous a hW)).sub
    ((hk.mul (Along.of_curve hy)).mul hl)
  have ha (t : ℝ) : ContDiff ℝ 1 (affine ω b t) := ho.add (contDiff_const.smul hb)
  have he (t : ℝ) : transport a (affine ω b t) = affine (transport a ω) (transport a b) t := by
    funext x
    have h₁ := ho.differentiable one_ne_zero x
    have h₂ := hb.differentiable one_ne_zero x
    simp only [affine,transport,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
      fderiv_add h₁ (h₂.const_smul t),fderiv_const_smul h₂ t,
      _root_.add_apply,_root_.smul_apply]
    ring
  convert! hu using 1
  · funext t x
    rw [source_velocity hν hW (ha t),he]
    rfl
  funext t x
  rw [drive_velocity hν (smooth_source hν hW (ha t)) (ha t) hb,
    source_velocity hν hW (ha t),he]
  simp only [kappa,Along.change,Along.factor,driveTest,drive,Pi.sub_apply,Pi.mul_apply,Pi.add_apply,
    Frame.source,affine,Pi.smul_apply,smul_eq_mul]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Variation
end
