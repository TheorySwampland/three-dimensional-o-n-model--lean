module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Angle.Cost
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! Commutation of the radial derivative with both angular derivatives
of a magnetic diameter. Only joint smoothness at the fixed radius and
the unit directions is needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Angle

open QFTInfra.Foundation
open Real Filter
open scoped Topology RealInnerProductSpace ContDiff

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → ℝ → E} {r t : ℝ}

private theorem radial_germ (hs : ContDiffAt ℝ ∞ (Function.uncurry f) (r, t)) :
    (fun p : ℝ × ℝ => deriv (fun x => f x p.2) p.1) =ᶠ[𝓝 (r, t)]
      (fun p => fderiv ℝ (Function.uncurry f) p (1, 0)) := by
  filter_upwards [(hs.of_le (m := 1) (by simp)).eventually (by simp)] with p hp
  exact ((hp.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt p.1
    ((hasDerivAt_id' p.1).prodMk (hasDerivAt_const _ p.2))).deriv

private theorem angular_germ (hs : ContDiffAt ℝ ∞ (Function.uncurry f) (r, t)) :
    (fun p : ℝ × ℝ => deriv (f p.1) p.2) =ᶠ[𝓝 (r, t)]
      (fun p => fderiv ℝ (Function.uncurry f) p (0, 1)) := by
  filter_upwards [(hs.of_le (m := 1) (by simp)).eventually (by simp)] with p hp
  exact ((hp.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt p.2
    ((hasDerivAt_const _ p.1).prodMk (hasDerivAt_id' p.2))).deriv

private theorem slice_deriv {h : ℝ × ℝ → E} {p : ℝ → ℝ × ℝ} {z : ℝ × ℝ}
    (hs : ContDiffAt ℝ ∞ h (p t)) (hd : HasDerivAt p z t) (w : ℝ × ℝ) :
    HasDerivAt (fun x => fderiv ℝ h (p x) w)
      (fderiv ℝ (fderiv ℝ h) (p t) z w) t := by
  have hh := ((hs.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
  have hl := (hh.comp_hasDerivAt t hd).clm_apply (hasDerivAt_const t w)
  rw [map_zero, add_zero] at hl
  exact hl

private theorem mixed_deriv (hs : ContDiffAt ℝ ∞ (Function.uncurry f) (r, t)) :
    HasDerivAt (fun x => deriv (f x) t) (deriv (fun y => deriv (fun x => f x y) r) t) r := by
  have hl := slice_deriv (p := fun x => (x, t)) hs
    ((hasDerivAt_id' r).prodMk (hasDerivAt_const _ t)) (0, 1)
  have hr := slice_deriv (p := fun y => (r, y)) hs
    ((hasDerivAt_const _ r).prodMk (hasDerivAt_id' t)) (1, 0)
  have he := hs.isSymmSndFDerivAt (by simp) (1, 0) (0, 1)
  have hg : (fun y => deriv (fun x => f x y) r) =ᶠ[𝓝 t]
      (fun y => fderiv ℝ (Function.uncurry f) (r, y) (1, 0)) :=
    (radial_germ hs).comp_tendsto (continuous_const.prodMk continuous_id |>.tendsto t)
  have hleft : (fun x => deriv (f x) t) =ᶠ[𝓝 r]
      (fun x => fderiv ℝ (Function.uncurry f) (x, t) (0, 1)) :=
    (angular_germ hs).comp_tendsto (continuous_id.prodMk continuous_const |>.tendsto r)
  have hdleft : HasDerivAt (fun x => deriv (f x) t)
      (fderiv ℝ (fderiv ℝ (Function.uncurry f)) (r, t) (1, 0) (0, 1)) r :=
    hl.congr_of_eventuallyEq hleft
  have hdright : HasDerivAt (fun y => deriv (fun x => f x y) r)
      (fderiv ℝ (fderiv ℝ (Function.uncurry f)) (r, t) (0, 1) (1, 0)) t :=
    hr.congr_of_eventuallyEq hg
  rw [hdright.deriv, ← he]
  exact hdleft

private theorem mixed_deriv_twice (hs : ∀ t, ContDiffAt ℝ ∞ (Function.uncurry f) (r, t)) :
    HasDerivAt (fun x => deriv (deriv (f x)) t)
      (deriv (deriv (fun y => deriv (fun x => f x y) r)) t) r := by
  have hs' : ContDiffAt ℝ ∞ (Function.uncurry (fun x => deriv (f x))) (r, t) :=
    (((hs t).fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const).congr_of_eventuallyEq
      (angular_germ (hs t))
  have he := mixed_deriv hs'
  have hg : (fun y => deriv (fun x => deriv (f x) y) r) =
      deriv (fun y => deriv (fun x => f x y) r) :=
    funext fun s => (mixed_deriv (hs s)).deriv
  rw [hg] at he
  exact he

variable {U : ℝ → Point 2 → E} {D : Point 2 → E} {x y : Point 2}

private theorem smooth_circle
    (hs : ∀ x, radius x = 1 → ContDiffAt ℝ ∞ (Function.uncurry U) (r, x))
    (ho : Ortho x y) (t : ℝ) :
    ContDiffAt ℝ ∞ (Function.uncurry fun s => U s ∘ arc x y) (r, t) :=
  (hs _ (ho.rotated t).left).comp (r, t)
    (f := fun p : ℝ × ℝ => (p.1, arc x y p.2))
    (contDiffAt_fst.prodMk ((arc_smooth x y).contDiffAt.comp _ contDiffAt_snd))

private theorem scale_circle
    (hd : ∀ x, radius x = 1 → D x = r • deriv (fun t => U t x) r)
    (ho : Ortho x y) :
    D ∘ arc x y = r • (fun t => deriv (fun s => U s (arc x y t)) r) :=
  funext fun t => hd _ (ho.rotated t).left

theorem hasDerivAt_first (hr : 0 < r)
    (hs : ∀ x, radius x = 1 → ContDiffAt ℝ ∞ (Function.uncurry U) (r, x))
    (hd : ∀ x, radius x = 1 → D x = r • deriv (fun t => U t x) r)
    (ho : Ortho x y) :
    HasDerivAt (fun t => first (U t) x y) (r⁻¹ • first D x y) r := by
  rw [first, scale_circle hd ho, deriv_const_smul_field, inv_smul_smul₀ hr.ne']
  exact mixed_deriv (smooth_circle hs ho 0)

theorem hasDerivAt_second (hr : 0 < r)
    (hs : ∀ x, radius x = 1 → ContDiffAt ℝ ∞ (Function.uncurry U) (r, x))
    (hd : ∀ x, radius x = 1 → D x = r • deriv (fun t => U t x) r)
    (ho : Ortho x y) :
    HasDerivAt (fun t => second (U t) x y) (r⁻¹ • second D x y) r := by
  have he (f : ℝ → E) : deriv (r • f) = r • deriv f :=
    funext fun _ => deriv_const_smul_field _ _
  rw [second, scale_circle hd ho, he, he, Pi.smul_apply, inv_smul_smul₀ hr.ne']
  exact mixed_deriv_twice (smooth_circle hs ho)

end

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {U : ℝ → Point 2 → E} {D : Point 2 → E} {r : ℝ}

theorem hasDerivAt_test (hr : 0 < r)
    (hs : ∀ x, radius x = 1 → ContDiffAt ℝ ∞ (Function.uncurry U) (r, x))
    (hd : ∀ x, radius x = 1 → D x = r • deriv (fun t => U t x) r) (i : Fin 3) :
    HasDerivAt (fun t => test (U t) i) (r⁻¹ • test D i) r := by
  have h₁ := pair_e (show (0 : Fin 3) ≠ 1 by decide)
  have h₂ := pair_e (show (0 : Fin 3) ≠ 2 by decide)
  fin_cases i
  · change HasDerivAt (fun t => test (U t) 0) (r⁻¹ • test D 0) r
    simp only [test_zero, trace, smul_comm r⁻¹ (1 / 3 : ℝ), smul_neg r⁻¹, smul_add r⁻¹]
    exact ((hasDerivAt_second hr hs hd h₁).add
      (hasDerivAt_second hr hs hd h₂)).neg.const_smul (1 / 3 : ℝ)
  · exact hasDerivAt_first hr hs hd h₁
  · exact hasDerivAt_first hr hs hd h₂

/-- The radial derivative of the complete angular mass. -/
theorem hasDerivAt_mass (hr : 0 < r)
    (hs : ∀ x, radius x = 1 → ContDiffAt ℝ ∞ (Function.uncurry U) (r, x))
    (hd : ∀ x, radius x = 1 → D x = r • deriv (fun t => U t x) r) :
    HasDerivAt (fun t => mass (test (U t))) (2 / r * rate (U r) D) r := by
  unfold mass rate
  rw [Finset.mul_sum]
  refine HasDerivAt.fun_sum fun i _ => ?_
  have h := (hasDerivAt_test hr hs hd i).norm_sq
  rw [real_inner_smul_right, ← mul_assoc, ← div_eq_mul_inv] at h
  exact h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Angle
end
