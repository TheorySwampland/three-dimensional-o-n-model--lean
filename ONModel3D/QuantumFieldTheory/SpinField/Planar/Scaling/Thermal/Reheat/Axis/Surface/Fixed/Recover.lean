module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Fixed.Recover
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Fixed.Mixed.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Drift.Input
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Fixed.Recover.Physical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Fixed.Recover.Choose
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Fixed.Budget
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith

/-! Recover the symmetric window estimate from one positive-mass
comparison with a fixed physical test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Fixed.Recover

open Equator Equator.Loop Equator.Loop.Time Equator.Loop.Time.Fixed
open Equator.Loop.Time.Fixed.Recover

open MeasureTheory Real Set StatisticalMechanics
open Potential (cutoff cutoff_range cutoff_smooth)

variable {p x T K C : ℝ} {n : ℕ}
    {ρ : ProbabilityMeasure ℝ} {A : ℝ → ℝ → ℝ}

/-- One positive-mass test bounds the fixed-aperture profile by its local budget. -/
theorem cost (hIn : Surface.Drift.Input) (τ : Length.Band) (hp : 0 < p) (hx : exp x ≤ 1/16)
    (hρ : ∀ᵐ κ ∂ρ.toMeasure, κ ∈ Ioo (1:ℝ) 2) (hT : 0 < T) (hn : 0 < Ratio.mass T n)
    (hm : Measurable (Function.uncurry A)) (hC : 0 ≤ C) (hK : 0 ≤ K)
    (hk : ∀ s, |Probe.test ρ T n s A| ≤
      K * (1 + ∫ u in 0..T, budget (Surface.entropy τ) p x (s+u)))
    (hA : ∀ s, ∀ t ∈ Icc 0 T, ∀ κ ∈ Ioo (1:ℝ) 2,
      |A (κ*exp (s+t)) (exp (s+t)) - Equator.Loop.Time.profile (Surface.entropy τ) p (s,x)/16| ≤
        C * (budget (Surface.entropy τ) p x (s+t) + ∫ v in 0..(T+2), budget (Surface.entropy τ) p x (s+v))) :
    ∀ s, |Equator.Loop.Time.profile (Surface.entropy τ) p (s,x)| ≤
      (1+(16/Ratio.mass T n)*K+(16/Ratio.mass T n)*(C*(1+T))) *
        (1+∫ u in -(T+2)..(T+2), budget (Surface.entropy τ) p x (s+u)) := by
  let Y := budget (Surface.entropy τ) p x
  let R := T+2
  let M := Ratio.mass T n
  let L := 16/M
  let D := C*(1+T)
  have hR : 0 < R := by dsimp [R]; positivity
  have hM : 0 < M := hn
  have hL : 0 < L := div_pos (by norm_num) hM
  have hD : 0 ≤ D := by dsimp [D]; positivity
  intro s
  let W := Mixed.window (Surface.entropy τ) p x R s
  let q := Equator.Loop.Time.profile (Surface.entropy τ) p (s,x)/16
  let F (z : ℝ × ℝ) := A (Probe.inner s z) (Probe.scale s z)
  have hW : 0 ≤ W := Surface.Fixed.Mixed.window_nonneg hIn τ hp hx hR.le s
  have hshift : IntervalIntegrable (fun u => Y (s+u)) volume 0 T := by
    simpa only [sub_self,add_sub_cancel_left] using
      (budget_integrable hIn τ hp hx s (s+T)).comp_add_left s
  have hFM : Measurable F := hm.comp
    ((measurable_snd.mul (Probe.observed_scale ρ T s).measurable).prodMk
      (Probe.observed_scale ρ T s).measurable)
  have htail : (∫ v in 0..R, Y (s+v)) ≤ W := by
    rw [intervalIntegral.integral_comp_add_left,add_zero]
    exact Surface.Fixed.Mixed.segment hIn τ hp hx (sub_le_self s hR.le) (le_add_of_nonneg_right hR.le) le_rfl
  have htime : (∫ u in 0..T, Y (s+u)) ≤ W := by
    rw [intervalIntegral.integral_comp_add_left,add_zero]
    exact Surface.Fixed.Mixed.segment hIn τ hp hx (sub_le_self s hR.le) (le_add_of_nonneg_right hT.le)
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
  have hprofile : L*|M*q| = |Equator.Loop.Time.profile (Surface.entropy τ) p (s,x)| := by
    rw [abs_mul,abs_of_pos hM]
    dsimp only [L,q]
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 16)]
    field_simp [hM.ne']
  change |Equator.Loop.Time.profile (Surface.entropy τ) p (s,x)| ≤ (1+L*K+L*D)*(1+W)
  rw [← hprofile]
  refine (mul_le_mul_of_nonneg_left htest hL.le).trans ?_
  nlinarith only [hW,mul_nonneg hL.le hD]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Fixed.Recover
end


noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Fixed.Recover

open Equator Equator.Loop Equator.Loop.Time Equator.Loop.Time.Fixed
open Equator.Loop.Time.Fixed.Recover

open MeasureTheory Real Set StatisticalMechanics

variable {p x : ℝ}

theorem physical_of_price (hIn : Surface.Drift.Input) (hp : 0 < p) (hx : exp x ≤ 1/16)
    (hprice : ∀ (ρ : ProbabilityMeasure ℝ) (n : ℕ) (a : ℝ),
      (∀ᵐ κ ∂ρ.toMeasure, κ ∈ Ioo (1:ℝ) 2) → a ∈ Ioc 0 (π/2) →
      ∃ K : ℝ, 0 ≤ K ∧ ∀ τ : Length.Band, ∀ s,
        |Probe.test ρ 1 n s (fun R r => Probe.impulse (Surface.entropy τ) R r -
          Probe.central (Surface.entropy τ) R r a)| ≤
          K*(1+∫ u in (0:ℝ)..1, budget (Surface.entropy τ) p x (s+u))) :
    ∃ (T : ℝ) (n : ℕ) (a K : ℝ) (ρ : ProbabilityMeasure ℝ),
      0 < T ∧ 0 < Ratio.mass T n ∧ a ∈ Ioc 0 (exp x/64) ∧ 0 ≤ K ∧
      (∀ᵐ κ ∂ρ.toMeasure, κ ∈ Ioo (1:ℝ) 2) ∧
      ∀ τ : Length.Band, ∀ s, |Probe.test ρ T n s (read (Surface.entropy τ) x a)| ≤
        K*(1+∫ u in 0..T, budget (Surface.entropy τ) p x (s+u)) := by
  obtain ⟨n,a,D,ρ,hn,ha,hD,hρ,hc⟩ := exists_comparison hIn hx
  have ha' : a ∈ Ioc 0 (π/2) := ⟨ha.1,by linarith only [ha.2,hx,pi_gt_three]⟩
  obtain ⟨K,hK,hJ⟩ := hprice ρ n a hρ ha'
  refine ⟨1,n,a,D+(1/32:ℝ)*K,ρ,zero_lt_one,hn,ha,by positivity,hρ,fun τ s => ?_⟩
  let U := Probe.test ρ 1 n s (read (Surface.entropy τ) x a)
  let V := Probe.test ρ 1 n s (fun R r => Probe.impulse (Surface.entropy τ) R r -
    Probe.central (Surface.entropy τ) R r a)
  let B := ∫ u in (0:ℝ)..1, budget (Surface.entropy τ) p x (s+u)
  have hB : 0 ≤ B := intervalIntegral.integral_nonneg_of_forall zero_le_one fun _ =>
    zero_le_one.trans (budget_one hIn τ hp hx _)
  have ht : |U| ≤ |U-(1/32:ℝ)*V|+(1/32:ℝ)*|V| := by
    have h := abs_sub_le U ((1/32:ℝ)*V) 0
    simpa only [sub_zero,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/32)] using h
  change |U| ≤ (D+(1/32:ℝ)*K)*(1+B)
  refine (ht.trans (add_le_add (hc τ s) (mul_le_mul_of_nonneg_left (hJ τ s)
    (by norm_num : (0:ℝ) ≤ 1/32)))).trans ?_
  nlinarith only [mul_nonneg hD hB]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Fixed.Recover
end
