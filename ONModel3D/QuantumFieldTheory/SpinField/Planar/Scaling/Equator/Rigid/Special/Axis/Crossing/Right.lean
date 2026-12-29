module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Crossing.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.Reflect
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.Frame

/-! The ordinary spectral boost is the vacuum modular motion on
every smooth compact window supported in the right wedge. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Crossing

open MeasureTheory Filter QFTInfra.Foundation UniqueCFT.Modular Margin
open Critical.Rotation (EnergyPoint)
open NonGaussian.Harmonic.Spectrum (Law Radial boost)
open Turn (Event origin lorentz)
open scoped ContDiff

variable {σ : Measure EnergyPoint} {G : Point 2 → ℝ} (h : Law G σ) (hr : Radial G)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {J : Lp ℂ 2 σ →ₗᵢ[ℂ] E} {S : StandardSubspace E} {f : Event → ℝ}

private theorem boost_zero (x : Lp ℂ 2 σ) : boostAction h hr 0 x = x := by
  apply Lp.ext
  filter_upwards [boostAction_apply h hr 0 x] with z hz
  simp only [hz,boost,Real.cosh_zero,Real.sinh_zero,one_mul,zero_mul,sub_self,add_zero,
    zero_smul]

theorem wedge_motion (hL : Contains J right S.toClosedSubmodule)
    (hR : Contains J left S.toClosedSubmodule.symplComp)
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (hp : tsupport f ⊆ right)
    {x : Lp ℂ 2 σ} (hx : ⇑x =ᵐ[σ] fun z => ∫ p, (f p : ℂ) * Boost.wave (origin p z))
    (s : ℝ) : motion S s (J x) = J (boostAction h hr s x) := by
  have := h.locallyFinite
  let v := fun t => boostAction h hr t x
  let w := fun t => boostAction h hr t (reflected h hr x)
  have h₁ (t : ℝ) : ⇑(v t) =ᵐ[σ] fun z =>
      ∫ p, (f p : ℂ) * Boost.wave (origin (lorentz t p) z) := by
    simp_rw [Turn.origin_lorentz]
    exact (boostAction_apply h hr t x).trans
      ((Turn.boost_preserving h hr t).quasiMeasurePreserving.ae_eq_comp hx)
  have h₂ (t : ℝ) : ⇑(w t) =ᵐ[σ] fun z =>
      ∫ p, (f p : ℂ) * Boost.wave (origin (Turn.flip (lorentz t p)) z) := by
    have he (p : Event) (z : EnergyPoint) :
        origin (Turn.flip (lorentz t p)) z = origin (Turn.flip p) (boost 0 t z) := by
      rw [← Turn.origin_lorentz]
      simp only [origin,Turn.flip_time,Turn.flip_longitudinal,Turn.flip_transverse,
        Turn.lorentz_time,Turn.lorentz_longitudinal,Turn.lorentz_transverse,mul_neg,← neg_add]
    simp_rw [he]
    exact (boostAction_apply h hr t _).trans
      ((Turn.boost_preserving h hr t).quasiMeasurePreserving.ae_eq_comp
        (reflected_transform h hr f x hx))
  have hv (t : ℝ) : ‖v t‖ ≤ ‖x‖ := (LinearIsometry.norm_map _ _).le
  have hw (t : ℝ) : ‖w t‖ ≤ ‖x‖ := by
    unfold w
    rw [LinearIsometry.norm_map,norm_reflected]
  have hid := compact_tests hv hw (fun t => hL.lower t hf hc hp (h₁ t))
    (fun t => hR.upper t hf hc hp (h₂ t)) (fun _ hY hk _ hy =>
      ⟨_,sample (h.cone.mono fun _ hz => hz 0) (fun _ hy' => hp hy') hY hk hf.continuous hc
        hy h₁ h₂⟩) s
  simpa only [v,boost_zero] using hid

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Crossing
