module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Expansion.Direction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Insertion.Bare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Tangent.Affine
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Representation.Wall.Quote
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A variation off both marked sites is exactly the integrated connected third moment, with neither endpoint coefficient differentiated. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Representation.Variation

open Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point)
open Equator.Quiet.Profile.Insertion (Frame CompactSource PositiveSource Rate cut cut_mem cut_zero cut_one)
open Critical NonGaussian Stress.Fixed
open Source.Insertion (cov cum)
open scoped Topology

open Expansion (tiltLeg)
variable {F : Frame} {f g ω : Point 2 → ℝ} {p : Site} {a l : ℝ}

theorem off (hl : 0 < l)
    (hs : ∀ x, g x ≠ 0 → 4*l ≤ ‖x - F.position p‖) :
    tiltLeg F l p f g ω = 0 := by
  have he : g (F.position p) = 0 := by
    by_contra h
    have hh := hs _ h
    rw [sub_self,norm_zero] at hh
    linarith only [hh,hl]
  have hr : F.removed l p g = 0 := by
    funext x
    by_cases hx : g x = 0
    · rw [Frame.removed,hx,zero_mul]; rfl
    rw [Frame.removed,cut_zero hl (hs x hx),mul_zero]; rfl
  rw [tiltLeg,hr,Insertion.field_zero,mul_zero,neg_zero,he,mul_zero,zero_smul,sub_zero]

theorem divide (F : Frame) (f : Point 2 → ℝ) (a : ℝ) (X Y Z : Observable) :
    cum F f X Y Z / a^2 = cum F f (a⁻¹ • X) (a⁻¹ • Y) Z := by
  rw [cum,cum,smul_mul_assoc,mul_smul_comm,Cloud.cov_smul,Cloud.cov_smul,Cloud.cov_smul,
    Cloud.cov_smul,Insertion.mean_smul,Insertion.mean_smul,div_eq_mul_inv,← inv_pow]
  ring

private theorem zero_cov (F : Frame) (f : Point 2 → ℝ) (X : Observable) :
    cov F f 0 X = 0 := by
  simpa only [zero_smul,zero_mul] using Cloud.cov_smul F f 0 X X


theorem effect (hρ : 0 < F.ρ) (hA : IsBoundedObservable F.A)
    (hf : CompactSource f) (hg : CompactSource g) (hl : 0 < l)
    (h₀ : ∀ x, g x ≠ 0 → 4*l ≤ ‖x - F.position 0‖)
    (hp : ∀ x, g x ≠ 0 → 4*l ≤ ‖x - F.position p‖) (ω : Point 2 → ℝ) (a : ℝ) :
    Tangent.effect F a l l p f g ω = ∫ x, g x * Wall.reading F a l p f ω x := by
  have hx := ((Expansion.limits hρ hA hf hg l 0 ω).1.smul (a⁻¹))
  have hy := ((Expansion.limits hρ hA hf hg l p ω).1.smul (a⁻¹))
  have he := Insertion.Density.cumulant hρ hg.integrable (Frame.covered_weight hρ hf) hx hy
  change deriv (Expansion.vary F a l l p f g ω) 0 = _
  rw [Expansion.vary_derivative hρ hA hf hg,off hl h₀,off hl hp,zero_cov,
    Insertion.cov_comm F f _ 0,zero_cov,add_zero,zero_add,divide]
  exact he.value

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Representation.Variation
end
