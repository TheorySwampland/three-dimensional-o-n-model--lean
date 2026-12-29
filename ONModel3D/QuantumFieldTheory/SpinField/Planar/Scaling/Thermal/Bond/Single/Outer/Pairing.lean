module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Outer.Physical

/-! Recover the physical dyadic covariance from the field pullback.
Centering the small pair suffices for any fixed outer observable. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Outer

open Critical Filter MeasureTheory Stress
open Critical.Interaction hiding radius
open NonGaussian (betaChi)
open QFTInfra.CFT QFTInfra.Foundation Stress.Geometry
open scoped Topology InnerProductSpace

variable {Q : FieldLaw 2} {K : Kernel 2} {Δ e a : ℝ} {A H : Infrared.Dipole}
    {hg : Dose.Leg.Geometry K Δ}
open Dose.Recovery (candidate)
open Equator.Law (dimension)
open Equator.Rigid (Measured Growth normalizedKernel)
open Bond.Stationary (spinLaw)
open Infrared Infrared.Correlation


open Collision (HasProducts)
open Reheat.Reconstruction hiding value inverted

theorem centered_inner (hQ : HasProducts Q) (X Y : Pulse)
    (hx : X.center = ∫ ω, X.pair.read ω ∂Q.toMeasure) :
    ⟪X.value hQ,Y.value hQ⟫_ℝ = X.gain * Y.gain * dipoleCov Q X.pair Y.pair := by
  have hi := X.pair.integrable_read hQ
  have hj := Y.pair.integrable_read hQ
  have h₁ := (X.pair.product hQ Y.pair).1
  have h₂ : Integrable (fun ω => (X.pair.read ω - X.center) * Y.pair.read ω) Q.toMeasure := by
    simp only [sub_mul]
    exact h₁.sub (hj.const_mul _)
  have h₃ : Integrable (fun ω => X.pair.read ω - X.center) Q.toMeasure :=
    hi.sub (integrable_const X.center)
  have hz : (∫ ω, X.pair.read ω - X.center ∂Q.toMeasure) = 0 := by
    rw [integral_sub hi (integrable_const X.center),integral_const,probReal_univ,one_smul,hx,sub_self]
  rw [L2.inner_def,dipoleCov_eq hQ,hx.symm]
  have he : ∀ᵐ ω ∂Q.toMeasure, ⟪X.value hQ ω,Y.value hQ ω⟫_ℝ =
      X.gain * Y.gain * ((X.pair.read ω - X.center) * Y.pair.read ω -
        (X.pair.read ω - X.center) * Y.center) := by
    filter_upwards [X.value_ae hQ,Y.value_ae hQ] with ω hω hω'
    rw [hω,hω',Real.inner_apply]
    ring
  rw [integral_congr_ae he,integral_const_mul,integral_sub h₂ (h₃.mul_const _),integral_mul_const,
    hz,zero_mul,sub_zero]

theorem leg_scale (Δ : ℝ) (s : Spacing) (g : RealTest) :
    Pulse.leg Δ s g = s.val^Δ • Infrared.resize g s.val := by
  apply SchwartzMap.ext
  intro x
  change s.val^(Δ-3) * g (s.val⁻¹ • x) = s.val^Δ * Infrared.resize g s.val x
  rw [resize_apply g s.property,Real.rpow_sub s.property,show s.val^(3:ℝ) = s.val^3 by norm_cast]
  ring

theorem scale_read (Δ : ℝ) (s : Spacing) (X : Pulse) (ω : Field 2) :
    (X.scale Δ 0 s).pair.read ω = s.val^(2*Δ) * (X.pair.scale s.val).read ω := by
  have he (g : RealTest) : magnetic ω (Pulse.leg Δ s g) =
      (s.val^Δ:ℝ) * magnetic ω (Infrared.resize g s.val) := by
    rw [leg_scale,Collision.magnetic_smul_test]
  rw [show s.val^(2*Δ) = s.val^Δ * s.val^Δ by rw [two_mul,Real.rpow_add s.property]]
  simp only [Pulse.scale,Dipole.read,he,Dipole.scale,map_mul,Complex.conj_ofReal]
  rw [mul_mul_mul_comm,← Complex.ofReal_mul,Complex.re_ofReal_mul]

theorem chain_pair (hs : Scales Q Δ) (hQ : HasProducts Q) (X Y : Pulse)
    (hx : X.center = ∫ ω, X.pair.read ω ∂Q.toMeasure) (e : ℝ) (k : ℕ) :
    ⟪(X.chain Δ e k).value hQ,Y.value hQ⟫_ℝ =
      X.gain * Y.gain * (one Q Δ Y.pair X.pair k / Moment.weight e k) := by
  let s := reciprocalScale (Pulse.mesh k)
  have he : s.val = (2:ℝ)^k := by
    simp [s,reciprocalScale,Pulse.mesh,one_div]
  have hv : action hs s ((X.chain Δ e k).value hQ) =
      (Pulse.mesh k).val^(-e) • X.value hQ := by
    rw [Pulse.chain,Pulse.scale_value X hQ Δ _ _ hs,map_smul,Pulse.composition hs,
      show Dilation.mesh (Pulse.mesh k) s = ⟨1,one_pos⟩ from
        Subtype.ext (mul_inv_cancel₀ (Pulse.mesh k).property.ne')]
    apply congrArg (_ • ·)
    apply Lp.ext
    refine (Lp.coeFn_compMeasurePreserving (X.value hQ) (preserves hs ⟨1,one_pos⟩)).trans ?_
    refine Eventually.of_forall fun ω => congrArg (X.value hQ) ?_
    apply ContinuousLinearMap.ext
    intro g
    change (1:ℝ) ^ (Δ-3) * ω (Dilation.pull (reciprocalScale ⟨1,one_pos⟩) g) = ω g
    rw [Real.one_rpow,one_mul]
    apply congrArg ω
    apply SchwartzMap.ext
    intro x
    change g ((1:ℝ)⁻¹ • x) = _
    rw [inv_one,one_smul]
  have hd : dipoleCov Q X.pair (Y.scale Δ 0 s).pair =
      s.val^(2*Δ) * dipoleCov Q X.pair (Y.pair.scale s.val) := by
    rw [dipoleCov_eq hQ,dipoleCov_eq hQ,← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun ω => by dsimp only; rw [scale_read]; ring)
  rw [← (action hs s).inner_map_map,hv,real_inner_smul_left,
    ← show (Y.scale Δ 0 s).value hQ = action hs s (Y.value hQ) by
      rw [Y.scale_value hQ Δ 0 s hs,neg_zero,Real.rpow_zero,one_smul],centered_inner hQ X _ hx,hd,he]
  change _ * (X.gain * ((s.val^(-0:ℝ))*Y.gain) * _) = _
  rw [neg_zero,Real.rpow_zero,one_mul,one,Moment.weight,
    show (Pulse.mesh k).val = ((2:ℝ)^k)⁻¹ by simp [Pulse.mesh,one_div],
    Real.inv_rpow (by positivity)]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Outer
end
