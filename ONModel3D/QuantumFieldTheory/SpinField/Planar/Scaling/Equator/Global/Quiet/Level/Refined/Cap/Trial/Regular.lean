module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Arc.Unique
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

/-! Exterior agreement of two scalar observables determines the value at every compact positive source. No extension to all vectors is required. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Trial

open Critical Critical.Interaction Filter MeasureTheory Real Set
open Planar.Recovery.Plane.Footprint (planeLift)
open Scalar (Test)
open QFTInfra.Foundation (Point)
open scoped Topology Matrix

variable {Q : FieldLaw 2} {c Δ R : ℝ} {d : Scalar.Law Q c Δ}

def Regular (d : Scalar.Law Q c Δ) (F : Test Q c → ℝ) : Prop :=
  ∀ b : Test Q c, b.Good (π/2) → ∀ w : ℂ, ∀ θ ∈ Ioc 0 (π/2),
    Difference.Rapid (F ∘ Arc.point b d w) θ

def Away (z : ℂ) (R : ℝ) (a : Test Q c) : Prop :=
  ∀ x ∈ tsupport ⇑a.f, R < radius (x - planeLift z)

theorem route (a : Test Q c) (d : Scalar.Law Q c Δ) (z : ℂ) (R : ℝ) :
    ∃ (b : Test Q c) (w : ℂ), b.Good (π/2) ∧ Arc.point b d w (π/2) = a ∧
      ∀ᶠ θ in 𝓝[>] (0:ℝ), Away z R (Arc.point b d w θ) := by
  obtain ⟨w,hw,hu⟩ := Arc.distant a d ((R+z.im)/4)
  let b := (a.offset d.conformal w).turn d.tilts hu
  have hb : b.Good (π/2) := (a.offset d.conformal w).upright d.tilts hu
  refine ⟨b,w,hb,?_,?_⟩
  · rw [Arc.point_eq hb]
    refine Test.ext (SchwartzMap.ext fun x => ?_)
    change Relocate.shift (-w) _ x = _
    rw [Relocate.shift_apply]
    change Relocate.shift w a.f (tiltMatrix (- -(π/2)) *ᵥ
      (tiltMatrix (-(π/2)) *ᵥ (x+planeLift (-w)))) = _
    have he : planeLift (-w) = -planeLift w := by
      ext i
      fin_cases i <;> simp [planeLift]
    rw [tiltMatrix_cancel,Relocate.shift_apply,he,← sub_eq_add_neg,sub_add_cancel]
  filter_upwards [(b.good.and (b.nearby hb)).filter_mono
    (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))] with θ hθ x hx
  rw [Arc.point_eq hθ.1] at hx
  have hz := (b.turn d.tilts hθ.1).shifted_support (w := -w) hx
  have hp := b.join d.tilts hθ.1 hθ.2 _ hz
  rw [tiltMatrix_zero,cos_pi_div_two,sin_pi_div_two,zero_mul,one_mul,zero_add] at hp
  change 0 < x 2 + (-w).im at hp
  rw [Complex.neg_im] at hp
  have hm := (norm_le_pi_norm (x-planeLift z) 2).trans (Collision.norm_le_radius _)
  change ‖x 2 - z.im‖ ≤ _ at hm
  rw [Real.norm_eq_abs] at hm
  linarith only [(le_abs_self _).trans hm,hw,hp]

theorem unique {F J : Test Q c → ℝ} {z : ℂ}
    (hF : Regular d F) (hJ : Regular d J)
    (he : ∀ a : Test Q c, Away z R a → F a = J a) (a : Test Q c) :
    F a = J a := by
  obtain ⟨b,w,hb,ha,ho⟩ := route a d z R
  let p := Arc.point b d w
  have hz : ∀ᶠ θ in 𝓝[>] (0:ℝ), ((F ∘ p) - (J ∘ p)) θ = 0 :=
    ho.mono fun _ h => sub_eq_zero.mpr (he _ h)
  have ht := Difference.through (fun θ hθ => (hF b hb w θ hθ).sub (hJ b hb w θ hθ))
    (half_pos pi_pos) hz
  rw [Pi.sub_apply,Function.comp_apply,Function.comp_apply,ha] at ht
  exact sub_eq_zero.mp ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Trial
end
