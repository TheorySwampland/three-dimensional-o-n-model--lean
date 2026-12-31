module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Expansion.Affine
import Mathlib.Tactic.Ring

/-! Linearity of the derivative in the spatial perturbation, including the hole terms. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Expansion

open Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point)
open Equator.Quiet.Profile.Insertion (Frame CompactSource)
open Critical NonGaussian Stress.Fixed
open Source.Insertion

variable {F : Frame} {f g k W ω b : Point 2 → ℝ}

theorem limits (hρ : 0 < F.ρ) (hA : IsBoundedObservable F.A)
    (hf : CompactSource f) (hg : CompactSource g) (u : ℝ) (z : Site) (ω : Point 2 → ℝ) :
    IsBoundedObservable (F.insert u z f ω) ∧ IsBoundedObservable (tiltLeg F u z f g ω) := by
  simpa only [show affine f g 0 = f by simp [affine]] using
    (leg_path hρ hA hf hg u z ω).bounded

private theorem combo (hρ : 0 < F.ρ) (hg : CompactSource g) (hk : CompactSource k)
    (t u : ℝ) (z : Site) (f ω : Point 2 → ℝ) :
    tiltLeg F u z f (affine g k t) ω =
      tiltLeg F u z f g ω - (-t) • tiltLeg F u z f k ω := by
  have he : F.removed u z (affine g k t) =
      affine (F.removed u z g) (F.removed u z k) t := by
    funext x
    simp only [Frame.removed,affine,Pi.smul_apply,Pi.add_apply,smul_eq_mul]
    ring
  rw [tiltLeg,tiltLeg,tiltLeg,he,field hρ (hg.removed F u z) (hk.removed F u z)]
  funext σ
  simp only [Pi.sub_apply,Pi.smul_apply,Pi.add_apply,Pi.neg_apply,Pi.mul_apply,smul_eq_mul,affine]
  ring

private theorem second_linear {X Y Z : Observable} (hw : IsBoundedObservable (F.weight f))
    (hx : IsBoundedObservable X) (hy : IsBoundedObservable Y) (hz : IsBoundedObservable Z)
    (t : ℝ) : cov F f X (Y - (-t) • Z) = cov F f X Y + t*cov F f X Z := by
  rw [cov_comm,Cloud.cov_sub hw hy (hz.smul _) hx,Cloud.cov_smul,
    cov_comm _ _ Y,cov_comm _ _ Z]
  ring

theorem vary_affine (hρ : 0 < F.ρ) (hA : IsBoundedObservable F.A)
    (hf : CompactSource f) (hg : CompactSource g) (hk : CompactSource k)
    (ω : Point 2 → ℝ) (a u v : ℝ) (z : Site) (t : ℝ) :
    deriv (vary F a u v z f (affine g k t) ω) 0 =
      deriv (vary F a u v z f g ω) 0 + t * deriv (vary F a u v z f k ω) 0 := by
  have hw := Frame.covered_weight hρ hf
  obtain ⟨hx,h₁⟩ := limits hρ hA hf hg u 0 ω
  obtain ⟨hy,h₂⟩ := limits hρ hA hf hg v z ω
  have h₃ := (limits hρ hA hf hk u 0 ω).2
  have h₄ := (limits hρ hA hf hk v z ω).2
  have hm := Frame.covered_field hρ hg
  have hn := Frame.covered_field hρ hk
  rw [vary_derivative hρ hA hf (compact hg hk t),vary_derivative hρ hA hf hg,
    vary_derivative hρ hA hf hk,combo hρ hg hk,combo hρ hg hk,field hρ hg hk,
    show F.field g + t • F.field k = F.field g - (-t) • F.field k by rw [neg_smul,sub_neg_eq_add],
    Cloud.cov_sub hw h₁ (h₃.smul _) hy,Cloud.cov_smul,second_linear hw hx h₂ h₄,
    cum,second_linear hw (X := F.insert u 0 f ω * F.insert v z f ω) (hx.mul hy) hm hn,second_linear hw hx hm hn,second_linear hw hy hm hn]
  unfold cum
  ring

theorem vary_add (hρ : 0 < F.ρ) (hA : IsBoundedObservable F.A)
    (hf : CompactSource f) (hg : CompactSource g) (hk : CompactSource k)
    (ω : Point 2 → ℝ) (a u v : ℝ) (z : Site) :
    deriv (vary F a u v z f (g+k) ω) 0 =
      deriv (vary F a u v z f g ω) 0 + deriv (vary F a u v z f k ω) 0 := by
  simpa only [affine,one_smul,one_mul] using vary_affine hρ hA hf hg hk ω a u v z 1

theorem vary_smul (hρ : 0 < F.ρ) (hA : IsBoundedObservable F.A)
    (hf : CompactSource f) (hg : CompactSource g)
    (ω : Point 2 → ℝ) (a u v : ℝ) (z : Site) (t : ℝ) :
    deriv (vary F a u v z f (t • g) ω) 0 = t * deriv (vary F a u v z f g ω) 0 := by
  have h := vary_affine hρ hA hf hg hg ω a u v z (t-1)
  rw [affine,sub_smul,one_smul,← add_sub_assoc,add_comm g,add_sub_cancel_right] at h
  rw [h]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Expansion
end
