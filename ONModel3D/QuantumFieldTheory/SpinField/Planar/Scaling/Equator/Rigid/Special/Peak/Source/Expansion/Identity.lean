module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Expansion.Direction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Cloud.Endpoint
import Mathlib.Tactic.Ring

/-! Separate the affine source response from the two derivatives of the endpoint coefficients. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Expansion

open Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point)
open Equator.Quiet.Profile.Insertion (Frame CompactSource)
open Critical NonGaussian Stress.Fixed
open Source.Insertion

variable {F : Frame} {f g k W ω b : Point 2 → ℝ}

private theorem support {f g : ℝ → Point 2 → ℝ} (h : Curve f g) :
    CompactSource (f 0) ∧ CompactSource (g 0) := by
  obtain ⟨K,hK,hc⟩ := h.compact
  exact ⟨⟨(h.integrated _).1,HasCompactSupport.of_support_subset_isCompact hK
    (fun x hx => Classical.byContradiction fun h => hx (hc 0 x h).1)⟩,
    ⟨(h.integrated _).2,HasCompactSupport.of_support_subset_isCompact hK
    (fun x hx => Classical.byContradiction fun h => hx (hc 0 x h).2)⟩⟩

private theorem move_leg (F : Frame) (u : ℝ) (z : Site) (f ω b : Point 2 → ℝ) :
    leg F u z f ω b = tiltLeg F u z f (driveTest F f ω b) ω -
      (Source.Insertion.drift F.ν (F.t+ω (F.position z))*f (F.position z)*b (F.position z)) •
        F.point (F.position z) := by
  funext σ
  simp only [leg,charge,tiltLeg,driveTest,Pi.mul_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
  ring

theorem identity (hν : IsFreeBoundaryState betaChi F.ν) (hρ : 0 < F.ρ)
    (hA : IsBoundedObservable F.A) (hW : Continuous W) (hK : HasCompactSupport W)
    (ho : Continuous ω) (hb : Continuous b) (u v : ℝ) (z : Site) (a : ℝ) :
    let f := F.source W ω
    let g := driveTest F f ω b
    F.response u v z W ω b / a^2 = deriv (vary F a u v z f g ω) 0 -
      (Source.Insertion.drift F.ν (F.t+ω 0)/a*f 0*b 0) * cov F f (F.point 0) (Cloud.leg F a v z f ω) -
      (Source.Insertion.drift F.ν (F.t+ω (F.position z))/a*f (F.position z)*b (F.position z)) *
        cov F f (Cloud.leg F a u 0 f ω) (F.point (F.position z)) := by

  intro f g
  have he : CompactSource f ∧ CompactSource g := by
    simpa only [zero_smul,add_zero] using support (source_curve hν hW hK ho hb)
  obtain ⟨hx,h₁⟩ := limits hρ hA he.1 he.2 u 0 ω
  obtain ⟨hy,h₂⟩ := limits hρ hA he.1 he.2 v z ω
  have hw := Frame.covered_weight hρ he.1
  rw [Source.Insertion.response_eq hν hρ hA hW hK ho hb,vary_derivative hρ hA he.1 he.2,
    move_leg,move_leg,Cloud.cov_sub hw h₁ ((point_bounded hρ _).smul _) hy,Cloud.cov_smul,
    cov_comm _ _ (F.insert u 0 f ω),Cloud.cov_sub hw h₂ ((point_bounded hρ _).smul _) hx,
    Cloud.cov_smul,cov_comm _ _ (tiltLeg F v z f g ω),cov_comm _ _ (F.point (F.position z)),
    Cloud.leg,Cloud.leg,Frame.position_zero,Cloud.cov_smul,
    cov_comm _ _ (F.point 0) (a⁻¹ • F.insert v z f ω),Cloud.cov_smul,cov_comm _ _ (F.insert v z f ω) (F.point 0)]
  simp only [f,g,div_eq_mul_inv,← inv_pow]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Expansion
end
