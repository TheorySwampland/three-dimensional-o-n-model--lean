module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Fixed.Mixed.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Mean
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Ratio.Column
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Recover the local fixed-aperture cost from the physical radius test and
an error paid by the unsmoothed budget. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Fixed.Recover

open MeasureTheory Real Set StatisticalMechanics
open NonGaussian (betaChi)
open Plane (entropy)
open Potential (cutoff cutoff_range cutoff_smooth)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {p x T K C : ℝ} {n : ℕ}
    {ρ : ProbabilityMeasure ℝ} {A : ℝ → ℝ → ℝ}

/-- One positive-mass test bounds the fixed-aperture profile by its local budget. -/
theorem cost (hν : IsFreeBoundaryState betaChi ν) (hp : 0 < p) (hx : exp x ≤ 1/16)
    (hρ : ∀ᵐ κ ∂ρ.toMeasure, κ ∈ Ioo (1:ℝ) 2) (hT : 0 < T) (hn : 0 < Ratio.mass T n)
    (hm : Measurable (Function.uncurry A)) (hC : 0 ≤ C) (hK : 0 ≤ K)
    (hk : ∀ s, |Probe.test ρ T n s A| ≤
      K * (1 + ∫ u in 0..T, budget (entropy ν) p x (s+u)))
    (hA : ∀ s, ∀ t ∈ Icc 0 T, ∀ κ ∈ Ioo (1:ℝ) 2,
      |A (κ*exp (s+t)) (exp (s+t)) - profile (entropy ν) p (s,x)/16| ≤
        C * (budget (entropy ν) p x (s+t) + ∫ v in 0..(T+2), budget (entropy ν) p x (s+v))) :
    Cost (entropy ν) p x := by
  let Y := budget (entropy ν) p x
  let R := T+2
  let M := Ratio.mass T n
  let L := 16/M
  let D := C*(1+T)
  have hR : 0 < R := by dsimp [R]; positivity
  have hM : 0 < M := hn
  have hL : 0 < L := div_pos (by norm_num) hM
  have hD : 0 ≤ D := by dsimp [D]; positivity
  refine ⟨1+L*K+L*D,R,by positivity,hR,?_⟩
  intro s
  let W := Mixed.window (entropy ν) p x R s
  let q := profile (entropy ν) p (s,x)/16
  let F (z : ℝ × ℝ) := A (Probe.inner s z) (Probe.scale s z)
  have hW : 0 ≤ W := Mixed.window_nonneg hν hp hx hR.le s
  have hshift : IntervalIntegrable (fun u => Y (s+u)) volume 0 T := by
    simpa only [sub_self,add_sub_cancel_left] using
      (budget_integrable hν hp hx s (s+T)).comp_add_left s
  have hFM : Measurable F := hm.comp
    ((measurable_snd.mul (Probe.observed_scale ρ T s).measurable).prodMk
      (Probe.observed_scale ρ T s).measurable)
  have htail : (∫ v in 0..R, Y (s+v)) ≤ W := by
    rw [intervalIntegral.integral_comp_add_left,add_zero]
    exact Mixed.segment hν hp hx (sub_le_self s hR.le) (le_add_of_nonneg_right hR.le) le_rfl
  have htime : (∫ u in 0..T, Y (s+u)) ≤ W := by
    rw [intervalIntegral.integral_comp_add_left,add_zero]
    exact Mixed.segment hν hp hx (sub_le_self s hR.le) (le_add_of_nonneg_right hT.le)
      (add_le_add_right (le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 2)) s)
  have hdom : ∀ᵐ z ∂Probe.product ρ T, |F z - q| ≤ C * (Y (s+z.1)+W) := by
    filter_upwards [Probe.supports hρ T] with z hz
    exact (hA s z.1 hz.1 z.2 hz.2).trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl htail) hC)
  let E (z : ℝ × ℝ) := cutoff T n z.1 * (F z-q)
  let bound (u : ℝ) := C * (Y (s+u)+W)
  have hb : IntervalIntegrable bound volume 0 T := (hshift.add intervalIntegrable_const).const_mul C
  have hb' : Integrable (fun z : ℝ × ℝ => bound z.1) (Probe.product ρ T) := hb.1.comp_fst _
  have he' : ∀ᵐ z ∂Probe.product ρ T, |E z| ≤ bound z.1 := by
    filter_upwards [hdom] with z hz
    change |cutoff T n z.1 * (F z-q)| ≤ bound z.1
    rw [abs_mul,abs_of_nonneg (cutoff_range T n z.1).1]
    exact (mul_le_of_le_one_left (abs_nonneg _) (cutoff_range T n z.1).2).trans hz
  have he : Integrable E (Probe.product ρ T) := by
    refine hb'.mono' (((cutoff_smooth T n).continuous.measurable.comp measurable_fst).mul
      (hFM.sub measurable_const)).aestronglyMeasurable ?_
    simpa only [Real.norm_eq_abs] using he'
  have hbound : (∫ z, bound z.1 ∂Probe.product ρ T) ≤ D*W := by
    rw [Probe.product,integral_fun_fst bound,probReal_univ,one_smul,
      ← intervalIntegral.integral_of_le hT.le]
    rw [show (∫ u in 0..T, bound u) = C*((∫ u in 0..T, Y (s+u))+T*W) by
      simp only [bound,intervalIntegral.integral_const_mul,
        intervalIntegral.integral_add hshift intervalIntegrable_const,
        intervalIntegral.integral_const,sub_zero,smul_eq_mul]]
    exact (mul_le_mul_of_nonneg_left (add_le_add htime le_rfl) hC).trans_eq (by dsimp [D]; ring)
  have hc : Integrable (fun z : ℝ × ℝ => cutoff T n z.1*q) (Probe.product ρ T) :=
    ((((cutoff_smooth T n).continuous.intervalIntegrable 0 T).1).comp_fst ρ.toMeasure).mul_const q
  have hmass : (∫ z, cutoff T n z.1*q ∂Probe.product ρ T) = M*q := by
    rw [integral_mul_const,Probe.product,integral_fun_fst (cutoff T n),probReal_univ,one_smul,
      ← intervalIntegral.integral_of_le hT.le]
    rfl
  have hsplit : Probe.test ρ T n s A = (∫ z, E z ∂Probe.product ρ T) + M*q := by
    change (∫ z, cutoff T n z.1 * F z ∂Probe.product ρ T) = _
    simp_rw [show ∀ z, cutoff T n z.1 * F z = E z + cutoff T n z.1*q by
      intro z; simp only [E,mul_sub,sub_add_cancel]]
    rw [integral_add he hc,hmass]
  have herror : |∫ z, E z ∂Probe.product ρ T| ≤ D*W :=
    (abs_integral_le_integral_abs.trans (integral_mono_ae he.abs hb' he')).trans hbound
  have htest : |M*q| ≤ K*(1+W)+D*W := by
    rw [← add_sub_cancel_left (∫ z, E z ∂Probe.product ρ T) (M*q),← hsplit]
    exact (abs_sub _ _).trans (add_le_add
      ((hk s).trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl htime) hK)) herror)
  have hprofile : L*|M*q| = |profile (entropy ν) p (s,x)| := by
    rw [abs_mul,abs_of_pos hM]
    dsimp only [L,q]
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 16)]
    field_simp [hM.ne']
  change |profile (entropy ν) p (s,x)| ≤ (1+L*K+L*D)*(1+W)
  rw [← hprofile]
  refine (mul_le_mul_of_nonneg_left htest hL.le).trans ?_
  nlinarith only [hW,mul_nonneg hL.le hD]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Fixed.Recover
end
