module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local.Word
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local.Reflect
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Spectrum.Result

/-! The magnetic profile of every joint limit has no finite bound at the origin, because it is a mixture of Yukawa kernels. A joint limit therefore carries all data of the scaling limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local

open MeasureTheory Filter Set QFTInfra.Foundation
open Harmonic
open Harmonic.Magnetic (length)
open Harmonic.Pair (axisPoint)
open scoped Topology
variable {ι : Type} {U : Ultrafilter ι} {v : ι → ℕ} {ν : ProbabilityMeasure (SpinConfiguration 2)} {η : ℝ}
  {f : Filter ι} {F : Critical.Spacing → SpinConfiguration 2 → SpinField.Field 2}

/-- The magnetic profile diverges at the origin. -/
theorem magnetic_blow [f.NeBot] (h : Limit.Joint ν η f v) (hη : 0 < η) (hη' : η < 1/8) (K : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ y : Point 2, y ≠ 0 → ‖y‖ ≤ δ → K ≤ Pair.profile ν f v .magnetic y := by
  obtain ⟨μ,hμ,-⟩ := Spectrum.representation h hη hη' .magnetic
  set g := Pair.profile ν f v .magnetic
  have he : axisPoint 1 ≠ 0 := fun h₀ => by
    have := axis_norm 1
    rw [h₀,norm_zero,abs_one] at this
    exact zero_ne_one this
  have hp : 0 < g (axisPoint 1) := Pair.profile_pos h .magnetic he
  have hl₀ : 0 < length (axisPoint 1) := Magnetic.length_pos he
  set l := length (axisPoint 1)
  refine ⟨min (l/3) (l*g (axisPoint 1)/(3*(|K|+1))),by positivity,fun y hy hyδ => ?_⟩
  have hy₀ : 0 < length y := Magnetic.length_pos hy
  have h₁ := (norm_length y).2
  have h₂ : length y ≤ l := by linarith only [h₁,hyδ,min_le_left (l/3) (l*g (axisPoint 1)/(3*(|K|+1)))]
  have h₃ : l*g (axisPoint 1)/length y ≤ g y := by
    rw [hμ.value hy,hμ.value he,mul_div_right_comm,← integral_const_mul]
    refine integral_mono_ae (((hμ.integrable _ hl₀).div_const _).const_mul _) ((hμ.integrable _ hy₀).div_const _)
      (hμ.nonneg.mono fun m hm => ?_)
    change l/length y*(Real.exp (-(l*m))/l) ≤ Real.exp (-(length y*m))/length y
    rw [div_mul_div_comm,mul_comm (length y) l,mul_div_mul_left _ _ hl₀.ne']
    exact div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right h₂ hm))) hy₀.le
  refine le_trans ?_ h₃
  rw [le_div_iff₀ hy₀]
  have h₄ : length y*(|K|+1) ≤ l*g (axisPoint 1) := by
    have h₅ := hyδ.trans (min_le_right (l/3) _)
    rw [le_div_iff₀ (by positivity)] at h₅
    have h₆ := mul_le_mul_of_nonneg_right h₁ (by positivity : 0 ≤ |K|+1)
    linarith only [h₅,h₆]
  have h₇ := mul_le_mul_of_nonneg_right (le_abs_self K) hy₀.le
  linarith only [h₄,h₇,hy₀]

theorem World.of_scope (h : Limit.Joint ν η U v) {P : ℕ → Prop} (hs : Long.Profile.Scope ν η P)
    (hp : ∀ᶠ i in (U : Filter ι), P (v i)) (hη : 0 < η) (hη' : η < 1/8) : World ν η U v :=
  ⟨h,⟨P,hs,hp⟩,hη,hη',magnetic_blow h hη hη'⟩

/-- Every joint limit under a vanishing fourth cumulant is a scaling limit of the critical state. -/
theorem World.of_joint (h : Limit.Joint ν η U v) (hF : IsNormalized ν F) (hW : VanishingFourth ν F) (hη : 0 < η)
    (hη' : η < 1/8) : World ν η U v :=
  World.of_scope h (Long.Profile.Scope.of_vanishing h.free hF hW hη hη') h.selected hη hη'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local
end
