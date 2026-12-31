module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Deformation.Price
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The signed change of a mask is a difference of two
positive perturbations with small coefficients. The smallness
survives projection because both have the same outer aperture. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Deformation

open Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point)
open Equator.Quiet.Profile.Insertion (Frame Pricing PositiveSource expense)
open Equator.Quiet.Profile.Price (Hole Paid)
open Stress.Fixed Decay

variable {F : Frame} {B r u v e : ℝ} {P : Pricing F.ν B}
    {q : Hole} {f g : Point 2 → ℝ} {a b : Mask}

theorem split (hf : PositiveSource f B) (ha : Shape r a) (hb : Shape r b)
    (he : 0 < e) (hc : ∀ x, |a x - b x| ≤ e) (F : Frame) (p : Site) :
    ∃ g : Point 2 → ℝ, PositiveSource g B ∧
      residual F a p f - residual F b p f = (2*e) • g - e • f := by
  let h (x : Point 2) := (b (x-F.position p) - a (x-F.position p) + e)/(2*e)
  have hm : Continuous h := by
    have ht : Continuous (fun x => x-F.position p) := continuous_id.sub continuous_const
    exact (((hb.continuous.comp ht).sub (ha.continuous.comp ht)).add continuous_const).div_const _
  have hy (x) : h x ∈ Icc (0:ℝ) 1 := by
    have hh := abs_le.mp (hc (x-F.position p))
    unfold h
    exact ⟨div_nonneg (by linarith only [hh.2]) (by positivity),
      (div_le_one (by positivity)).mpr (by linarith only [hh.1])⟩
  refine ⟨f*h,scaled hf hm hy,?_⟩
  funext x
  simp only [residual,removed,Pi.sub_apply,Pi.mul_apply,Pi.smul_apply,smul_eq_mul,h]
  field_simp
  ring

theorem field_scale (F : Frame) (f : Point 2 → ℝ) (c : ℝ) :
    F.field (c • f) = c • F.field f := by
  funext σ
  simp only [Frame.field,Pi.smul_apply,smul_eq_mul,mul_assoc,integral_const_mul]

theorem first_sub (hρ : 0 < F.ρ) (hu : 0 < u) (huv : u ≤ v)
    (hf : PositiveSource f B) (hg : PositiveSource g B)
    {f₁ f₂ : Point 2 → ℝ} (h₁ : PositiveSource f₁ B) (h₂ : PositiveSource f₂ B)
    (he : f₁-f₂ = (2*e) • g - e • f) (q : Hole) :
    first F u v q f f₁ - first F u v q f f₂ =
      (2*e) • first F u v q f g - e • first F u v q f f := by
  have hh : F.band u v q.x f₁ - F.band u v q.x f₂ =
      (2*e) • F.band u v q.x g - e • F.band u v q.x f := by
    funext x
    have ht := congrFun he x
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul] at ht
    simp only [Frame.band,Frame.blank,Frame.removed,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    rw [show f₁ x = 2*e*g x - e*f x + f₂ x from sub_eq_iff_eq_add.mp ht]
    ring
  have hf' := (hf.band F q.x hu huv).integrable
  have hg' := (hg.band F q.x hu huv).integrable
  simp only [first]
  rw [← Frame.mask_sub,← mul_sub,← Frame.field_sub hρ (h₁.band F q.x hu huv).integrable
    (h₂.band F q.x hu huv).integrable,hh,Frame.field_sub hρ (hg'.smul (2*e)) (hf'.smul e),
    field_scale,field_scale,mul_sub,mul_smul_comm,mul_smul_comm,Frame.mask_sub,
    Frame.mask_smul,Frame.mask_smul]

theorem first_error (h : F.Fits q u) (hu : 0 < u) (huv : u ≤ v)
    (hr : F.Ready P v) (hf : PositiveSource f B) (ha : Shape r a) (hb : Shape r b)
    (he : 0 < e) (hc : ∀ x, |a x - b x| ≤ e) :
    Paid (F.region q.x v) (F.site f)
      (first F u v q f (residual F a q.x f) - first F u v q f (residual F b q.x f))
      (3*e*(P.A * q.charge * (expense (8*v) * P.C))) := by
  obtain ⟨g,hg,hg'⟩ := split hf ha hb he hc F q.x
  rw [first_sub hr.smooth hu huv hf hg (positive F q.x hf ha) (positive F q.x hf hb) hg']
  refine (((linear h hu huv hr hf hg).smul (2*e)).sub
    ((linear h hu huv hr hf hf).smul e)).mono (le_of_eq ?_)
  rw [abs_of_pos (by positivity : 0 < 2*e),abs_of_pos he]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Deformation
end
