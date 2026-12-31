module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Passage.Edge
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Plane
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Window
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-! Test the conservation law with a quadratic spatial weight.
Only the ordinary radial moment of the two spatial components
survives in the derivative of the time component. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Trace.Scale

open Filter Set MeasureTheory Passage
open scoped ContDiff Topology InnerProductSpace

variable {q : ℝ} {w : Passage.Current}

def weight (q : ℝ) (y : ℂ) := plateAt q y * ‖y‖^2

def radial (w : Passage.Current) (t : ℝ) (y : ℂ) :=
  y.re • w 1 (t,y) + y.im • w 2 (t,y)

def mass (q : ℝ) (w : Passage.Current) (t : ℝ) :=
  ∫ y, weight q y • w 0 (t,y)

def moment (q : ℝ) (w : Passage.Current) (t : ℝ) :=
  ∫ y, plateAt q y • radial w t y

theorem smooth_weight (q : ℝ) : ContDiff ℝ ∞ (weight q) :=
  (plateAt_smooth q).mul (contDiff_norm_sq ℝ)

theorem compact_weight (hq : 0 < q) : HasCompactSupport (weight q) :=
  (plateAt_compact hq).mul_right

theorem continuous_moment (hq : 0 < q) (hw : ∀ k, Continuous (w k)) :
    Continuous (moment q w) := by
  have hr : Continuous (Function.uncurry (radial w)) :=
    ((Complex.continuous_re.comp continuous_snd).smul (hw 1)).add
      ((Complex.continuous_im.comp continuous_snd).smul (hw 2))
  refine continuousOn_univ.mp (continuousOn_integral_of_compact_support
    (f := fun t y => plateAt q y • radial w t y) (plateAt_compact hq).isCompact
    ((((plateAt_smooth q).continuous.comp continuous_snd).smul hr).continuousOn) ?_)
  intro t y _ hy
  rw [image_eq_zero_of_notMem_tsupport hy,zero_smul]

private theorem inside (hq : 0 < q) {y : ℂ} (hy : ‖y‖ < 4*q) :
    fderiv ℝ (weight q) y 1 = 2 * plateAt q y * y.re ∧
    fderiv ℝ (weight q) y Complex.I = 2 * plateAt q y * y.im := by
  have he : weight q =ᶠ[𝓝 y] fun z => ‖z‖^2 := by
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hy] with z hz
    rw [weight,plateAt_one hq (le_of_lt hz),one_mul]
  rw [he.fderiv_eq,plateAt_one hq hy.le,fderiv_norm_sq_apply]
  simp [two_smul,Complex.inner,two_mul]

def Remote (q : ℝ) (w : Passage.Current) : Prop :=
  ∀ k (p : ℝ × ℂ), 4*q ≤ ‖p.2‖ → |p.1| ≤ q/4 → w k p = 0

variable {f : ℝ → ℝ}

private theorem integrand (hq : 0 < q) (hd : Remote q w) (hf : ContDiff ℝ ∞ f)
    (cf : HasCompactSupport f) (hs : ∀ t, f t ≠ 0 → |t| ≤ q/4) (t : ℝ) (y : ℂ) :
    let φ := Test.prod f (weight q) hf (smooth_weight q) cf (compact_weight hq)
    (∑ k, ((gradient φ k).toFun (t,y) : ℂ) * w k (t,y)) =
      deriv f t • (weight q y • w 0 (t,y)) + (2*f t) • (plateAt q y • radial w t y) := by
  intro φ
  have hg (k) := gradient_prod hf (smooth_weight q) cf (compact_weight hq)
    (fun t => (hf.differentiable (by simp) t).hasDerivAt) k (t,y)
  rw [Fin.sum_univ_three,hg,hg,hg]
  simp only [show arrow 0 = (1,0) from rfl,show arrow 1 = (0,1) from rfl,
    show arrow 2 = (0,Complex.I) from rfl,
    map_zero,mul_zero,zero_mul,mul_one,zero_add,add_zero,radial,← Complex.coe_smul,
    smul_eq_mul,Complex.ofReal_mul]
  by_cases ht : f t = 0
  · simp [ht,mul_assoc]
  by_cases hy : 4*q ≤ ‖y‖
  · have hv (k) := hd k (t,y) hy (hs t ht)
    simp [hv]
  rw [(inside hq (not_le.mp hy)).1,(inside hq (not_le.mp hy)).2]
  push_cast
  ring

theorem weak (hq : 0 < q) (hd : Remote q w) (hw : ∀ k, Continuous (w k))
    (hg : ∀ φ, test (gradient φ) w = 0) (hf : ContDiff ℝ ∞ f)
    (cf : HasCompactSupport f) (hs : ∀ t, f t ≠ 0 → |t| ≤ q/4) :
    (∫ t, deriv f t • mass q w t + (2*f t) • moment q w t) = 0 := by
  let φ := Test.prod f (weight q) hf (smooth_weight q) cf (compact_weight hq)
  have hi := continuous_test (gradient φ) hw
  have he := hg φ
  rw [test,Measure.volume_eq_prod,integral_prod _ (by rwa [← Measure.volume_eq_prod])] at he
  refine Eq.trans (integral_congr_ae (.of_forall fun t => ?_)) he
  have h₀ : Integrable (fun y => weight q y • w 0 (t,y)) :=
    ((smooth_weight q).continuous.smul ((hw 0).comp (continuous_const.prodMk continuous_id)))
      |>.integrable_of_hasCompactSupport (compact_weight hq).smul_right
  have hr : Continuous (radial w t) :=
    (Complex.continuous_re.smul ((hw 1).comp (continuous_const.prodMk continuous_id))).add
      (Complex.continuous_im.smul ((hw 2).comp (continuous_const.prodMk continuous_id)))
  have h₁ : Integrable (fun y => plateAt q y • radial w t y) :=
    ((plateAt_smooth q).continuous.smul hr).integrable_of_hasCompactSupport
      (plateAt_compact hq).smul_right
  dsimp only [mass,moment]
  rw [← integral_smul,← integral_smul]
  refine (integral_add (h₀.smul (deriv f t)) (h₁.smul (2*f t))).symm.trans ?_
  exact integral_congr_ae (.of_forall fun y => (integrand hq hd hf cf hs t y).symm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Trace.Scale
end
