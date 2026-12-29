module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Definition.ConformalFieldTheory
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.Linarith

/-! A fixed compact moment window bounds the L² norm of a real
reading in terms of the uniform norm of its test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Spin.Unity

open Critical MeasureTheory Metric QFTInfra.Foundation
open Critical.Interaction (Kernel)
open scoped RealInnerProductSpace

variable {μ : FieldLaw 2} {K : Kernel 2}

private theorem reading_sq {g : RealTest} {i : Fin 2} {X : Lp ℝ 2 μ.toMeasure}
    (hx : X =ᵐ[μ.toMeasure] fun ω => ω (componentTest i g)) :
    ‖X‖^2 = mixedMoment μ (fun _ : Fin 2 => componentTest i g) := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def,mixedMoment]
  apply integral_congr_ae
  filter_upwards [hx] with ω hw
  rw [Real.inner_apply,hw,Fin.prod_univ_two]

/-- The constant is determined by one smooth cutoff of the support ball
and the absolute two-point kernel on that cutoff. -/
theorem exists_reading_bound (hm : RepresentsCompactMoments μ K)
    {r : ℝ} (hr : 0 < r) (i : Fin 2) :
    ∃ C ≥ (0:ℝ), ∀ {g : RealTest}, tsupport ⇑g ⊆ closedBall (0 : Point 2) r →
      ∀ {X : Lp ℝ 2 μ.toMeasure}, (X =ᵐ[μ.toMeasure] fun ω => ω (componentTest i g)) →
      ∀ {ε : ℝ}, 0 ≤ ε → (∀ y, |g y| ≤ ε) → ‖X‖ ≤ ε*C := by
  let cutoff : ContDiffBump (0 : Point 2) := ⟨r,r+1,hr,lt_add_one _⟩
  let F : RealTest := cutoff.hasCompactSupport.toSchwartzMap cutoff.contDiff
  let density (g : RealTest) (p : Config 2 2) :=
    K 2 (fun _ => i) p * ∏ j : Fin 2, g (p j)
  have hF : HasCompactSupport ⇑F := cutoff.hasCompactSupport
  have hF' := (hm 2 (fun _ => i) (fun _ => F) (fun _ => hF)).1
  let C := ∫ p, ‖density F p‖
  have hC : 0 ≤ C := integral_nonneg fun _ => norm_nonneg _
  refine ⟨Real.sqrt C,Real.sqrt_nonneg C,?_⟩
  intro g hg X hX ε hε hsup
  have hg' : HasCompactSupport ⇑g :=
    (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) hg
  have hratio (x : Point 2) : |g x| ≤ ε * F x := by
    by_cases hx : x ∈ closedBall (0 : Point 2) r
    · have he : F x = 1 := cutoff.one_of_mem_closedBall hx
      simpa only [he,mul_one] using hsup x
    · have he : g x = 0 := by
        by_contra hne
        exact hx (hg (subset_tsupport ⇑g hne))
      rw [he,abs_zero]
      exact mul_nonneg hε cutoff.nonneg
  have hF₀ (x : Point 2) : 0 ≤ F x := cutoff.nonneg
  obtain ⟨hint,hint_eq⟩ := hm 2 (fun _ => i) (fun _ => g) fun _ => hg'
  have hdom (p : Config 2 2) : ‖density g p‖ ≤ ε^2 * ‖density F p‖ := by
    simp only [density,Real.norm_eq_abs,abs_mul,Finset.abs_prod,abs_of_nonneg (hF₀ _)]
    have hp : (∏ j : Fin 2, |g (p j)|) ≤ ∏ j : Fin 2, ε * F (p j) :=
      Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun j _ => hratio (p j))
    rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin] at hp
    exact (mul_le_mul_of_nonneg_left hp (abs_nonneg _)).trans_eq (mul_left_comm _ _ _)
  have hsq : ‖X‖^2 ≤ ε^2 * C := calc
    ‖X‖^2 = ∫ p, density g p := (reading_sq hX).trans hint_eq
    _ ≤ ‖∫ p, density g p‖ := by rw [Real.norm_eq_abs]; exact le_abs_self _
    _ ≤ ∫ p, ‖density g p‖ := norm_integral_le_integral_norm _
    _ ≤ ε^2 * C := by
      change _ ≤ ε^2 * (∫ p, ‖density F p‖)
      rw [← integral_const_mul]
      exact integral_mono hint.norm (hF'.norm.const_mul _) hdom
  rw [← Real.sq_sqrt hC,← mul_pow] at hsq
  exact le_of_sq_le_sq hsq (mul_nonneg hε (Real.sqrt_nonneg _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Spin.Unity
end
