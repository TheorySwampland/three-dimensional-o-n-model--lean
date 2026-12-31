module

import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Insertion.Mean
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Expansion.Weight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Insertion.Response
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Cloud.Bilinear
import Mathlib.Tactic.Ring

/-! Differentiate both leg factors and the tilted expectation at fixed endpoint heights. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Expansion

open Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point)
open Equator.Quiet.Profile.Insertion (Frame CompactSource)
open Critical NonGaussian Stress.Fixed
open Source.Insertion

variable {F : Frame} {f g k W ω b : Point 2 → ℝ}

def vary (F : Frame) (a u v : ℝ) (z : Site) (f g ω : Point 2 → ℝ) (t : ℝ) :=
  F.pair u v z (affine f g t) ω / a^2

def tiltLeg (F : Frame) (u : ℝ) (z : Site) (f g ω : Point 2 → ℝ) :=
  -(bulk F u z f * F.field (F.removed u z g)) -
    (F.correction u z ω * g (F.position z)) • F.point (F.position z)

theorem field_path (hρ : 0 < F.ρ) (hf : CompactSource f) (hg : CompactSource g) :
    Tangent (fun t => F.field (affine f g t)) (fun _ => F.field g) := by
  have hc := Tangent.constant (Frame.covered_field hρ hf)
  have hd := Tangent.scaled (Frame.covered_field hρ hg)
    (fun t => hasDerivAt_id' t) (continuous_const (y := (1:ℝ)))
  simpa only [field hρ hf hg,sub_neg_eq_add,one_smul,zero_add] using hc.sub hd.neg

theorem leg_path (hρ : 0 < F.ρ) (hA : IsBoundedObservable F.A)
    (hf : CompactSource f) (hg : CompactSource g) (u : ℝ) (z : Site) (ω : Point 2 → ℝ) :
    Tangent (fun t => F.insert u z (affine f g t) ω)
      (fun t => tiltLeg F u z (affine f g t) g ω) := by
  have hr (t : ℝ) : affine (F.removed u z f) (F.removed u z g) t =
      F.removed u z (affine f g t) := by
    funext x
    simp only [Frame.removed,affine,Pi.smul_apply,Pi.add_apply,smul_eq_mul]
    ring

  have hd := field_path hρ (hf.removed F u z) (hg.removed F u z)
  simp only [hr] at hd
  have hs : IsBoundedObservable (QFTInfra.LatticeMaximalCorrelation.shift z F.A) := hA.translate z
  have hp := (Tangent.constant hs).mul hd.neg.exponential
  have hu : Tangent (fun t => bulk F u z (affine f g t))
      (fun t => -(bulk F u z (affine f g t) * F.field (F.removed u z g))) := by
    convert hp using 1
    · rfl
    funext t σ
    simp only [bulk,Pi.mul_apply,Pi.neg_apply,Pi.zero_apply,Pi.add_apply]
    ring
  refine hu.sub (Tangent.scaled (point_bounded hρ _) (fun t => ?_) continuous_const)
  simpa only [one_mul,affine,Pi.add_apply,Pi.smul_apply,smul_eq_mul] using ((((hasDerivAt_id' t).mul_const (g (F.position z))).const_add
    (f (F.position z))).const_mul (F.correction u z ω))

private theorem move (hρ : 0 < F.ρ) (hf : CompactSource f) (hg : CompactSource g)
    {X D : ℝ → Observable} (hx : Tangent X D) :
    HasDerivAt (fun t => F.mean (affine f g t) (X t))
      (F.mean f (D 0) + cov F f (X 0) (F.field g)) 0 := by
  have hw : Tangent (fun t => F.weight (affine f g t))
      (fun t => F.weight (affine f g t)*F.field g) := (field_path hρ hf hg).exponential
  have hh := tilted_derivative F.ν hx hw (mass_pos hw.bounded.1)
  have he : affine f g 0 = f := by simp [affine]
  change HasDerivAt _ (F.mean (affine f g 0) (D 0) +
    cov F (affine f g 0) (X 0) (F.field g)) 0 at hh
  rwa [he] at hh

theorem affine_covariance (hρ : 0 < F.ρ) (hf : CompactSource f) (hg : CompactSource g)
    {X Y D E : ℝ → Observable} (hx : Tangent X D) (hy : Tangent Y E) :
    HasDerivAt (fun t => cov F (affine f g t) (X t) (Y t))
      (cov F f (D 0) (Y 0) + cov F f (X 0) (E 0) +
        cum F f (X 0) (Y 0) (F.field g)) 0 := by
  have hh := (move hρ hf hg (hx.mul hy)).sub
    ((move hρ hf hg hx).mul (move hρ hf hg hy))
  refine hh.congr_deriv ?_
  have h₁ : IsBoundedObservable (D 0 * Y 0) := hx.bounded.2.mul hy.bounded.1
  have h₂ : IsBoundedObservable (X 0 * E 0) := hx.bounded.1.mul hy.bounded.2
  rw [show affine f g 0 = f by simp [affine],mean_add (Frame.covered_weight hρ hf) h₁ h₂]
  unfold cum cov
  ring

theorem vary_derivative (hρ : 0 < F.ρ) (hA : IsBoundedObservable F.A)
    (hf : CompactSource f) (hg : CompactSource g)
    (ω : Point 2 → ℝ) (a u v : ℝ) (z : Site) :
    deriv (vary F a u v z f g ω) 0 =
      (cov F f (tiltLeg F u 0 f g ω) (F.insert v z f ω) +
        cov F f (F.insert u 0 f ω) (tiltLeg F v z f g ω) +
        cum F f (F.insert u 0 f ω) (F.insert v z f ω) (F.field g))/a^2 := by
  have hh := (affine_covariance hρ hf hg (leg_path hρ hA hf hg u 0 ω)
    (leg_path hρ hA hf hg v z ω)).div_const (a^2)
  have he : affine f g 0 = f := by simp [affine]
  rw [he] at hh
  exact hh.deriv

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Expansion
end
