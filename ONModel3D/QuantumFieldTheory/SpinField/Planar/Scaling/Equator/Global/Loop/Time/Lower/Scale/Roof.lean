module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Arm.Line
public import UniqueCFT.Entropy.Pulse.NotchSeam
public import UniqueCFT.Entropy.Notch.Seam
import Mathlib.Tactic.Linarith

/-! A rigid planar rotation and horizontal removal erase every finite roof. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower

namespace Scale

open Set
open UniqueCFT.Geometry.Wedge
open UniqueCFT.Geometry.Pulse (develop plane plane_develop isOpen_develop)
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep UniqueCFT.Entropy.Pulse
open PulseWord.Algebra

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {N : Net H} {f : Profile} {A : Set ℂ}

theorem affine_avoid (hr : PlanarRigid Ω (planeNet N)) (hh : HorizontalRemoval N)
    (ho : IsOpen A) (a b : ℝ) :
    planeNet N A ≤ planeNet N (A ∩ {z : ℂ | z.im ≠ a*z.re+b}) := by
  have hu : IsOpen (A ∩ {z : ℂ | z.im ≠ a*z.re+b}) :=
    ho.inter (isOpen_ne_fun Complex.continuous_im (by fun_prop))
  rw [planeNet_open _ ho,planeNet_open _ hu]
  refine affine_line (x := -a) (y := 1) (c := -b) hr hh ?_ ho ?_
  · intro h
    have h₀ := h 0
    have h₁ := h Complex.I
    simp only [Complex.zero_re, Complex.zero_im, Complex.I_re, Complex.I_im] at h₀ h₁
    linarith only [h₀,h₁]
  · intro z hz hn
    refine ⟨_,isOpen_develop hu,?_,le_rfl⟩
    change z ∈ plane ⁻¹' develop _
    rw [plane_develop]
    exact ⟨hz,fun h => hn (by linarith only [show z.im = a*z.re+b from h])⟩

theorem avoid_roof (hr : PlanarRigid Ω (planeNet N)) (hh : HorizontalRemoval N)
    (hf : Roof f) (ho : IsOpen A) :
    planeNet N A ≤ planeNet N (A ∩ {z : ℂ | z.im ≠ f z.re}) := by
  induction hf generalizing A with
  | zero =>
    simpa only [Pi.zero_apply,zero_mul,add_zero] using affine_avoid hr hh ho 0 0
  | @hat q h k _ _ =>
    let B := A ∩ {z : ℂ | z.im ≠ 0}
    let C := B ∩ {z : ℂ | z.im ≠ (-k)*z.re+(h+k*q)}
    have hb : IsOpen B := ho.inter (isOpen_ne_fun Complex.continuous_im continuous_const)
    have hc : IsOpen C := hb.inter (isOpen_ne_fun Complex.continuous_im (by fun_prop))
    have he : planeNet N A ≤ planeNet N B := by
      simpa only [B,zero_mul,add_zero] using affine_avoid hr hh ho 0 0
    refine he.trans ((affine_avoid hr hh hb (-k) (h+k*q)).trans
      ((affine_avoid hr hh hc k (h-k*q)).trans (planeNet_monotone _ ?_)))
    rintro z ⟨⟨⟨hz,h₀⟩,h₁⟩,h₂⟩
    refine ⟨hz,?_⟩
    change z.im ≠ max 0 (h-k*|z.re-q|)
    intro hz'
    rcases le_total (h-k*|z.re-q|) 0 with h₃ | h₃
    · exact h₀ (hz'.trans (max_eq_left h₃))
    rw [max_eq_right h₃] at hz'
    rcases le_total q z.re with h₄ | h₄
    · rw [abs_of_nonneg (sub_nonneg.mpr h₄)] at hz'
      exact h₁ (by linarith only [hz'])
    · rw [abs_of_nonpos (sub_nonpos.mpr h₄)] at hz'
      exact h₂ (by linarith only [hz'])
  | @join f g hf _ ihf ihg =>
    have hb : IsOpen (A ∩ {z : ℂ | z.im ≠ f z.re}) :=
      ho.inter (isOpen_ne_fun Complex.continuous_im (hf.continuous.comp Complex.continuous_re))
    refine (ihf ho).trans ((ihg hb).trans (planeNet_monotone _ ?_))
    rintro z ⟨⟨hz,hf'⟩,hg'⟩
    refine ⟨hz,?_⟩
    change z.im ≠ max (f z.re) (g z.re)
    rcases le_total (f z.re) (g z.re) with h | h
    · rwa [max_eq_right h]
    · rwa [max_eq_left h]

theorem removable (hr : PlanarRigid Ω (planeNet N)) (hh : HorizontalRemoval N) :
    Notch.Removable (planeNet N) := by
  intro f hf U V W hu hv hw hc
  have ho : IsOpen (U ∩ {z : ℂ | z.im ≠ f z.re}) :=
    hu.inter (isOpen_ne_fun Complex.continuous_im (hf.continuous.comp Complex.continuous_re))
  exact (avoid_roof hr hh hf hu).trans
    (hh.join (t := 0) ho hv hw (fun z hz _ => hc z hz.1 hz.2))

end Scale

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end
