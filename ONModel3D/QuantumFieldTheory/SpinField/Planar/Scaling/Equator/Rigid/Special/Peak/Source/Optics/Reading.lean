module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Optics.Limit

/-! Read the same calibrated pair at two arbitrary positions.
The translation acts on both fields and leaves the logarithmic
aperture parameters unchanged. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Optics

open Filter MeasureTheory Real Set Cloud
open QFTInfra.Foundation (Point)
open Equator.Quiet.Profile.Insertion (Frame)
open Critical NonGaussian Stress.Fixed
open Deformation (Changes Drift reading)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {u : Ultrafilter ℕ} {F : ℕ → Frame}
    {C : ℝ} {a r x l : ℕ → ℝ} {φ : ℝ → ℝ} {f ω : Point 2 → ℝ} {p q : Point 2}
    {L R : ℝ → Decay.Mask}

theorem standard_forms (r s c : ℝ) (hr : 0 < r) (hs : 0 < s) :
    Forms (Decay.standard r s c) := ⟨⟨_,Decay.round hr⟩,⟨_,Decay.round hs⟩⟩

theorem translation_eq {t : ℕ → ℝ} {X : ℕ → Observable} (A : Mixed.Table u ν t X)
    (ht : Tendsto t u atTop) (hν : IsFreeBoundaryState betaChi ν) (hx : Mixed.Scalar u t X)
    (hf : Whole f) (hpq : p ≠ q) (φ : ℝ → ℝ) (ω : Point 2 → ℝ) :
    compactPair A φ (fun z => f (p+z)) (fun z => ω (p+z)) 0 (q-p) =
      compactPair A φ f ω p q := by
  unfold compactPair
  congr 1
  funext w
  have h₁ := standard_forms (exp (-w.1)) (exp (-w.2))
    (coefficientValue φ w.1 (f p) (ω p)) (exp_pos _) (exp_pos _)
  have h₂ := standard_forms (exp (-w.1)) (exp (-w.2))
    (coefficientValue φ w.1 (f q) (ω q)) (exp_pos _) (exp_pos _)
  simpa only [fixedPair,add_zero,add_sub_cancel,Decay.standard_eq] using
    translate_pair A ht hν hx hf hpq h₁ h₂

theorem translated (h : Route u F ν a r x l C φ)
    (A : Mixed.Table u ν (time F) (Reference.reading F a))
    (hx : Mixed.Scalar u (time F) (Reference.reading F a)) (hd : Drift φ)
    (hf : Whole f) (hp : 0 ≤ f) (hs : ContDiff ℝ 1 f) (hw : Continuous ω)
    (hpq : p ≠ q) (hL : Changes L) (hR : Changes R) (s t : ℝ) :
    Tendsto (fun w => Decay.pair A f p q (Deformation.reading φ (f p) (ω p) s L w)
      (Deformation.reading φ (f q) (ω q) t R w)) shrinking (𝓝 (compactPair A φ f ω p q)) := by
  have he := origin h A hd (hf.move p) (fun z => hp (p+z))
    (hs.comp (contDiff_const.add contDiff_id))
    (ω := fun z => ω (p+z)) (hw.comp (continuous_const.add continuous_id))
    (sub_ne_zero.mpr hpq.symm) hL hR s t
  rw [translation_eq A h.setup.top h.setup.free hx hf hpq] at he
  simp only [add_zero,add_sub_cancel] at he
  refine he.congr' ?_
  filter_upwards [hL.small φ (f p) (ω p) s one_pos,
    hR.small φ (f q) (ω q) t one_pos] with w h₁ h₂
  obtain ⟨_,_,h₁⟩ := h₁
  obtain ⟨_,_,h₂⟩ := h₂
  exact translate_pair A h.setup.top h.setup.free hx hf hpq
    ⟨⟨_,h₁.scalar⟩,_,h₁.spin.choose_spec.2⟩ ⟨⟨_,h₂.scalar⟩,_,h₂.spin.choose_spec.2⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Optics
end
