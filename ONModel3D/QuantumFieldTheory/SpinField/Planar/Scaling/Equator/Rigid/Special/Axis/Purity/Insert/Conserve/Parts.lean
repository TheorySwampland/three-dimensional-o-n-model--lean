module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert.Conserve.Orbit
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Causal
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! Divergence of smooth matrix elements at the origin suffices for the
conservation law of the smeared field. Translate both vectors and integrate
by parts against the compactly supported test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert.Conserve

open Filter MeasureTheory UniqueCFT.Geometry.Wedge
open Equator.Rigid.Special.Radial (Shift Clock arrow)
open scoped Topology InnerProductSpace ContDiff

attribute [local instance] volume_haar

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {R : ℝ × ℂ → Motion H} {x y : H}

/-- The matrix element translated in spacetime. -/
def coefficient (R : ℝ × ℂ → Motion H) (B : H →L[ℂ] H) (x y : H) (p : ℝ × ℂ) : ℂ :=
  ⟪R (-p) x,B (R (-p) y)⟫_ℂ

theorem coefficient_smooth (hx : Regular R x) (hy : Regular R y) (B : H →L[ℂ] H) :
    ContDiff ℝ ∞ (coefficient R B x y) :=
  hx.back.inner ℂ ((B.restrictScalars ℝ).contDiff.comp hy.back)

variable {B : Fin 3 → H →L[ℂ] H}

/-- Vanishing of the differential at the origin on a dense set of smooth vectors. -/
def Balanced (R : ℝ × ℂ → Motion H) (B : Fin 3 → H →L[ℂ] H) : Prop :=
  ∀ x y, Regular R x → Regular R y →
    ∑ k, fderiv ℝ (coefficient R (B k) x y) 0 (arrow k) = 0

theorem Balanced.at_point (hB : Balanced R B) (hR : Shift R)
    (hx : Regular R x) (hy : Regular R y) (p : ℝ × ℂ) :
    ∑ k, fderiv ℝ (coefficient R (B k) x y) p (arrow k) = 0 := by
  rw [← hB _ _ (hx.translate hR (-p)) (hy.translate hR (-p))]
  refine Finset.sum_congr rfl fun k _ => ?_
  have he : coefficient R (B k) (R (-p) x) (R (-p) y) =
      coefficient R (B k) x y ∘ (fun q => q+p) := by
    funext q
    simp only [coefficient,Function.comp_apply,neg_add,hR.add]
    rfl
  have hf := (coefficient_smooth hx hy (B k)).differentiable (by simp) (0+p)
  have hd := hf.hasFDerivAt.comp 0 ((hasFDerivAt_id (0 : ℝ × ℂ)).add_const p)
  simp only [id_eq,zero_add] at hd
  rw [he,hd.fderiv,ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply]

variable [CompleteSpace H]

private theorem parts (hR : Shift R) (hB : Balanced R B) (φ : Radial.Test)
    (hx : Regular R x) (hy : Regular R y) :
    ⟪x,Radial.smeared hR B (Radial.gradient φ) y⟫_ℂ = 0 := by
  let F (k : Fin 3) := coefficient R (B k) x y
  have hF (k : Fin 3) : ContDiff ℝ ∞ (F k) := coefficient_smooth hx hy (B k)
  have hf (k : Fin 3) : Integrable (fun p => fderiv ℝ φ.toFun p (arrow k) • F k p) :=
    ((Radial.gradient φ k).smooth.continuous.smul (hF k).continuous).integrable_of_hasCompactSupport
      (Radial.gradient φ k).compact.smul_right
  have hg (k : Fin 3) : Integrable (fun p => φ.toFun p • fderiv ℝ (F k) p (arrow k)) :=
    (φ.smooth.continuous.smul (((hF k).fderiv_right (m := ∞) (by simp)).continuous.clm_apply
      continuous_const)).integrable_of_hasCompactSupport φ.compact.smul_right
  have hi (k : Fin 3) : (∫ p, φ.toFun p • fderiv ℝ (F k) p (arrow k)) =
      -∫ p, fderiv ℝ φ.toFun p (arrow k) • F k p :=
    integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable (hf k) (hg k)
      ((φ.smooth.continuous.smul (hF k).continuous).integrable_of_hasCompactSupport φ.compact.smul_right)
      (fun p _ => φ.smooth.differentiable (by simp) p) (fun p _ => (hF k).differentiable (by simp) p)
  rw [Radial.smeared_inner]
  change (∫ p, ∑ k, ((fderiv ℝ φ.toFun p (arrow k) : ℝ) : ℂ) * F k p) = 0
  simp only [← Complex.real_smul]
  rw [integral_finsetSum _ (fun k _ => hf k)]
  have hsum : (∑ k, ∫ p, φ.toFun p • fderiv ℝ (F k) p (arrow k)) = 0 := by
    rw [← integral_finsetSum _ (fun k _ => hg k)]
    simp only [← Finset.smul_sum,F,hB.at_point hR hx hy,smul_zero,integral_zero]
  simpa only [hi,Finset.sum_neg_distrib,neg_eq_zero] using hsum

theorem Balanced.smeared_zero (hB : Balanced R B) (hR : Shift R) (φ : Radial.Test) :
    Radial.smeared hR B (Radial.gradient φ) = 0 := by
  let M := Radial.smeared hR B (Radial.gradient φ)
  have h (y : H) (hy : Regular R y) : M y = 0 :=
    (dense hR).eq_of_inner_right ℂ fun x hx => (parts hR hB φ hx hy).trans (inner_zero_right x).symm
  have he : IsClosed {y | M y = 0} := isClosed_eq M.continuous continuous_const
  exact ContinuousLinearMap.ext fun y => closure_minimal (fun u hu => h u hu) he (dense hR y)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert.Conserve
end
