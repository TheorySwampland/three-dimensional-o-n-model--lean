module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Word.Radial
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.View.Result
import Mathlib.MeasureTheory.Integral.Prod

/-! Signed real integration of angular and record tests. Positivity is imposed
on the density alone, so this also applies to a cosine insertion. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Word

open PhaseDiagram MeasureTheory Four.Stream
open scoped ENNReal

variable {N : ℕ+} {V E J : Type} {s L : ℝ} {G : Graph N V E}
  {p : Profile N V E} {X : Finset V} {Y : Finset E} {i : V} {k m : ℕ}
  {q : XY.Charge (Table V E)} {ξ : J → XY.Charge (Table V E)} {b : J → ℝ}

variable [Fintype V] [Fintype E] (G : Graph N V E) (hs : 0 < s)
  {F : Profile N V E → (Table V E → Circle) → ℝ}
include hs

theorem joint_pos (p : Profile N V E) (θ : Table V E → Circle) :
    0 < View.joint G s p θ :=
  mul_pos (View.rho_pos G hs p) (Real.exp_pos _)

theorem profile_lintegral (hf : Measurable (Function.uncurry F)) :
    (∫⁻ x, ENNReal.ofReal (F (View.record G s x) (View.phase G s x)) ∂G.snap s) =
      ∫⁻ z, ENNReal.ofReal (View.joint G s z.1 z.2 * F (View.clear G z.1) z.2)
        ∂(radial N V E).prod (XY.product (Table V E)) := by
  rw [View.integral G hs (fun r y => ENNReal.ofReal (F r y)) hf.ennreal_ofReal]
  exact lintegral_congr fun z => (ENNReal.ofReal_mul (joint_pos G hs z.1 z.2).le).symm

theorem profile_integrable (hf : Measurable (Function.uncurry F))
    (hi : Integrable (fun x => F (View.record G s x) (View.phase G s x)) (G.snap s)) :
    Integrable (fun z => View.joint G s z.1 z.2 * F (View.clear G z.1) z.2)
      ((radial N V E).prod (XY.product (Table V E))) := by
  refine ⟨((View.continuous_joint G s).measurable.mul
    (hf.comp (((View.continuous_clear G).measurable.comp measurable_fst).prodMk
      measurable_snd))).aestronglyMeasurable, ?_⟩
  have h₁ := (hasFiniteIntegral_iff_norm _).mp hi.2
  rw [profile_lintegral G hs (F := fun p θ => ‖F p θ‖) hf.norm] at h₁
  rw [hasFiniteIntegral_iff_norm]
  simpa only [norm_mul, Real.norm_of_nonneg (joint_pos G hs _ _).le] using h₁

theorem profile_integral (hf : Measurable (Function.uncurry F))
    (hi : Integrable (fun x => F (View.record G s x) (View.phase G s x)) (G.snap s)) :
    (∫ x, F (View.record G s x) (View.phase G s x) ∂G.snap s) =
      ∫ z, View.joint G s z.1 z.2 * F (View.clear G z.1) z.2
        ∂(radial N V E).prod (XY.product (Table V E)) := by
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hi,
    integral_eq_lintegral_pos_part_sub_lintegral_neg_part (profile_integrable G hs hf hi),
    profile_lintegral G hs hf, profile_lintegral G hs (F := fun p θ => -F p θ) hf.neg]
  simp only [mul_neg]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Word
end
