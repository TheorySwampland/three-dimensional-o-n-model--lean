module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Fixed.Join.Average
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Fixed.Mixed.Payment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Drift.Input
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Fixed.Join.Outer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Fixed.Relative
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Fixed.Join.Average
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Fixed.Join.Outer

/-! Combine the averaged disk error and the outer shoulder estimate
on a window whose width is fixed before choosing the row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Fixed.Join

open Equator Equator.Loop Equator.Loop.Time Equator.Loop.Time.Fixed
open Equator.Loop.Time.Fixed.Join

open MeasureTheory Real Set Filter StatisticalMechanics
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep

variable {S : Finset Sweep.Site → ℝ} {M p a x s t u R D : ℝ}


theorem average (hIn : Surface.Drift.Input) (τ : Length.Band) (hp : p ∈ Ioc (0:ℝ) (1/384))
    (hx : exp x ≤ 1/16) (ha : a ∈ Ioc (0:ℝ) (exp x/64)) (ht : s ≤ t) (hu : t ≤ u)
    (hv : u ≤ s+R) (hκ : exp u ≤ 2*exp t) (hD : 0 ≤ D)
    (hV : ∀ z ∈ Icc (1/32:ℝ) (1/16),
      |outerError (Surface.entropy τ) (exp t) (exp u+2*exp t) (exp x*z) a| ≤ D) :
    |Recover.read (Surface.entropy τ) x a (exp u) (exp t) - Equator.Loop.Time.profile (Surface.entropy τ) p (s,x)/16| ≤
      averagePrice p a * (budget (Surface.entropy τ) p x t +
        (∫ v in 0..R, budget (Surface.entropy τ) p x (s+v)) + D) := by
  let S := Surface.entropy τ
  let r := exp t
  let R' := exp u
  let J := Icc (1/32:ℝ) (1/16)
  let P := Equator.Loop.Time.profile S p (s,x)
  let K := 2*π*((R'+r)/r)
  let F (z : ℝ) := Recover.baseline S R' r + Quiet.shoulders S (exp x*z) a R' r
  let U (z : ℝ) := inner S r R' (exp x*z) a - single S r (exp x*z) a -
    r*Shoulder.force S r R' (exp x*z)
  let E (z : ℝ) := Radial.endpoint S (exp x*z) t u
  let G (z : ℝ) := 6*π*(|U z|+D) + 2*|E z-P|
  have hK₀ : 0 ≤ K := by dsimp only [K,r,R']; positivity
  have hK₁ : K ≤ 6*π := calc
    K ≤ 2*π*3 := mul_le_mul_of_nonneg_left
      ((div_le_iff₀ (exp_pos t)).mpr (by linarith only [hκ])) (by positivity)
    _ = _ := by ring
  have hs := Surface.strip τ
  have hle (z : ℝ) (hz : z ∈ J) : |F z-2*P| ≤ G z := by
    have he : F z-2*E z = K*(U z+outerError S r (R'+2*r) (exp x*z) a) := by
      simpa only [F,E,K,U,outerError,r,R',log_exp] using disk hs (exp_pos t) (exp_pos u) (exp x*z) a
    calc
      |F z-2*P| = |K*(U z+outerError S r (R'+2*r) (exp x*z) a)+2*(E z-P)| := by
        rw [← he]
        congr 1
        ring
      _ ≤ K*(|U z|+|outerError S r (R'+2*r) (exp x*z) a|)+2*|E z-P| := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul K,abs_mul (2:ℝ),abs_of_nonneg hK₀,abs_of_pos (show (0:ℝ) < 2 from two_pos)]
        exact add_le_add_left (mul_le_mul_of_nonneg_left (abs_add_le _ _) hK₀) _
      _ ≤ G z := add_le_add_left (mul_le_mul hK₁ (add_le_add_right (hV z hz) |U z|)
        (add_nonneg (abs_nonneg _) (abs_nonneg _)) (by positivity)) _
  obtain ⟨hiU,hU⟩ := Surface.Fixed.Mixed.payment hIn τ hp hx ha hu
  have hiU' : IntegrableOn (fun z => |U z|) J := hiU
  have hiE : IntegrableOn (fun z => |E z-P|) J := Surface.Fixed.Mixed.shifted_integrable hIn τ hp hx hu s
  have hiD : IntegrableOn (fun _ : ℝ => D) J := integrable_const _
  have hiA : IntegrableOn (fun z => |U z|+D) J := hiU'.add hiD
  have hiG : IntegrableOn G J := (hiA.const_mul (6*π)).add (hiE.const_mul 2)
  have hG : (∫ z in J, G z) =
      6*π*((∫ z in J, |U z|)+(1/32)*D)+2*(∫ z in J, |E z-P|) := by
    unfold G
    rw [integral_add (hiA.const_mul (6*π)) (hiE.const_mul 2),
      integral_const_mul,integral_const_mul,integral_add hiU' hiD,Mixed.width]
  have hm : Measurable F := anchored_measurable hs ha.1.le x r R'
  have hi : IntegrableOn (fun z => F z-2*P) J := by
    refine hiG.mono' (hm.sub_const _).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (show MeasurableSet J from measurableSet_Icc)] with z hz
    rw [Real.norm_eq_abs]
    exact hle z hz
  have hiP : IntegrableOn (fun _ : ℝ => 2*P) J := integrable_const _
  have hiF : IntegrableOn F J := (hi.add hiP).congr (.of_forall fun z => sub_add_cancel ..)
  have hread : Recover.read S x a R' r - P/16 = ∫ z in J, F z-2*P := by
    rw [integral_sub hiF hiP,Mixed.width]
    change (∫ z in J, F z) - P/16 = (∫ z in J, F z) - (1/32)*(2*P)
    ring
  have hB : 0 ≤ budget S p x t := zero_le_one.trans (budget_one hIn τ hp.1 hx t)
  have hW : 0 ≤ ∫ v in 0..R, budget S p x (s+v) :=
    intervalIntegral.integral_nonneg (by linarith only [ht,hu,hv])
      (fun v _ => zero_le_one.trans (budget_one hIn τ hp.1 hx _))
  rw [show Recover.read (Surface.entropy τ) x a (exp u) (exp t) - Equator.Loop.Time.profile (Surface.entropy τ) p (s,x)/16 =
    ∫ z in J, F z-2*P from hread,← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le hiG ?_).trans ?_
  · filter_upwards [ae_restrict_mem (show MeasurableSet J from measurableSet_Icc)] with z hz
    rw [Real.norm_eq_abs]
    exact hle z hz
  rw [hG]
  have hU' : (∫ z in J, |U z|) ≤ (1/tan (a/2)/p)*budget S p x t := hU
  refine (add_le_add
    (mul_le_mul_of_nonneg_left (add_le_add_left hU' ((1/32:ℝ)*D)) (by positivity))
    (mul_le_mul_of_nonneg_left (Surface.Fixed.Mixed.anchored hIn τ hp hx ht hu hv) zero_le_two)).trans ?_
  exact combine_price hp.1 (aperture_pos hx ha) hB hW hD

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Fixed.Join
end


noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Fixed.Join

open Equator Equator.Loop Equator.Loop.Time Equator.Loop.Time.Fixed
open Equator.Loop.Time.Fixed.Join

open MeasureTheory Real Set StatisticalMechanics
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open UniqueCFT.Selection.WingMotion (freeSlope)

variable {p x a b r X s t u T : ℝ}

theorem outer_bound (hIn : Surface.Drift.Input) (τ : Length.Band) (hp : p ∈ Ioc (0:ℝ) (1/384))
    (hx : exp x ≤ 1/16) (ha : a ∈ Ioc 0 (b/2)) (hb : 16*b ≤ exp x)
    (hr : 0 < r) (hX : r < X) :
    |outerError (Surface.entropy τ) r X b a| ≤ outerPrice p x a *
      (budget (Surface.entropy τ) p x (log r) + r/(X-r) *
        (∫ v in log r..log X, budget (Surface.entropy τ) p x v)) := by
  have hs (w : ℝ) (c : ℝ) (hc : c ∈ Ioc 0 (exp x)) :
      |freeSlope (Surface.entropy τ) c w - 0| ≤ 8*budget (Surface.entropy τ) p x w*(c/exp x)^(-p) := by
    rw [sub_zero,mul_right_comm]
    exact slope_bound hIn τ hp.1 hx hc w
  have h := relative (Z := fun _ => 0) hIn τ ⟨hp.1,by linarith only [hp.2]⟩
    ⟨exp_pos _,hx⟩ (fun w => zero_le_one.trans (budget_one hIn τ hp.1 hx w))
    (budget_integrable hIn τ hp.1 hx) (fun _ _ => intervalIntegrable_const) hs ha hb hX hr
  simpa only [outerError,outerPrice,mul_zero,sub_zero] using h

theorem outer_window (hIn : Surface.Drift.Input) (τ : Length.Band) (hp : p ∈ Ioc (0:ℝ) (1/384))
    (hx : exp x ≤ 1/16) (ha : a ∈ Ioc 0 (exp x/64))
    (ht : s ≤ t) (hv : t+2 ≤ s+T) (hκ : exp u ≤ 2*exp t)
    (z : ℝ) (hz : z ∈ Icc (1/32:ℝ) (1/16)) :
    |outerError (Surface.entropy τ) (exp t) (exp u+2*exp t) (exp x*z) a| ≤
      outerPrice p x a * (budget (Surface.entropy τ) p x t +
        ∫ v in 0..T, budget (Surface.entropy τ) p x (s+v)) := by
  have h₁ : a ≤ exp x*z/2 := by
    linarith only [ha.2,mul_le_mul_of_nonneg_left hz.1 (exp_pos x).le]
  have h₂ : 16*(exp x*z) ≤ exp x := by
    linarith only [mul_le_mul_of_nonneg_left hz.2 (exp_pos x).le]
  have h₃ : exp t < exp u+2*exp t := by linarith only [exp_pos t,exp_pos u]
  have hm := outer_bound hIn τ hp hx ⟨ha.1,h₁⟩ h₂ (exp_pos t) h₃
  rw [log_exp] at hm
  have h₄ : t ≤ log (exp u+2*exp t) := (log_exp t).symm.trans_le
    (log_le_log (exp_pos t) h₃.le)
  have hj := Surface.Fixed.Mixed.change hIn τ hp.1 hx ht h₄ ((next_log hκ).trans hv)
  have hq : exp t/(exp u+2*exp t-exp t) ≤ 1 :=
    (div_le_one (sub_pos.mpr h₃)).mpr (by linarith only [exp_pos u])
  refine hm.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_)
    (outerPrice_nonneg hp ha.1))
  exact (mul_le_of_le_one_left
    (intervalIntegral.integral_nonneg h₄ fun v _ => zero_le_one.trans (budget_one hIn τ hp.1 hx v))
    hq).trans ((le_add_of_nonneg_left (abs_nonneg _)).trans hj)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Fixed.Join
end
