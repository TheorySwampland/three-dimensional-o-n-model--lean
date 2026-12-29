module

public import UniqueCFT.Selection.PotentialSectorError
public import UniqueCFT.Selection.PotentialSectorArc
public import UniqueCFT.Selection.PotentialCapWeight
public import UniqueCFT.Entropy.Inner.Half
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity

/-! The straight-arm integral and finite arm length at arbitrary strip entropy.
The single-site bound suffices for compact time windows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Straight.Side.Sector

open Filter MeasureTheory Set Real
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep UniqueCFT.Entropy.Sweep.Inner
open UniqueCFT.Selection UniqueCFT.Selection.WingMotion

variable {S : Finset Sweep.Site → ℝ} {M c β : ℝ}

def armLength (D b : ℝ) := D * b ^ (-(1/3) : ℝ)

theorem armLength_measurable (D : ℝ) : Measurable (armLength D) :=
  measurable_const.mul (measurable_id.pow_const _)

def farLog (S : Finset Sweep.Site → ℝ) (c β t : ℝ) :=
  ∫ θ in Ioo 0 (π/2), farCharge c β 1 θ * fullProfile S (exp t) θ

theorem farLog_nonneg (hs : StripEntropy S M) (c : ℝ) (hβ : 0 < β) (t : ℝ) :
    0 ≤ farLog S c β t := by
  apply setIntegral_nonneg measurableSet_Ioo
  intro θ hθ
  exact mul_nonneg (farCharge.nonneg c hβ hθ.1 zero_le_one)
    (mul_nonneg zero_le_two (charge_nonneg hs (exp_pos t)
      ⟨hθ.1,hθ.2.trans_le (half_le_self pi_pos.le)⟩))

theorem measurable_farCharge (c β : ℝ) : Measurable (fun θ => farCharge c β 1 θ) := by
  unfold farCharge farEnd
  exact Measurable.ite (measurableSet_le measurable_const (by fun_prop))
    ((measurable_const.div measurable_id).mul_const _) measurable_const

theorem far_measurable (hs : StripEntropy S M) (c β : ℝ) : Measurable (farLog S c β) := by
  have hh : Measurable (fun z : ℝ × ℝ => farCharge c β 1 z.2 * fullProfile S (exp z.1) z.2) :=
    ((measurable_farCharge c β).comp measurable_snd).mul
      ((measurable_fullCharge_params hs (measurable_exp.comp measurable_fst) measurable_snd).const_mul 2)
  exact hh.stronglyMeasurable.integral_prod_right.measurable

theorem far_bound (hc : 0 < c) (hβ : 0 < β) {θ : ℝ} (hθ : 0 < θ) :
    ‖farCharge c β 1 θ‖ ≤ 1/c := by
  rw [Real.norm_of_nonneg (farCharge.nonneg _ hβ hθ zero_le_one)]
  unfold farCharge
  split
  next h =>
    rw [mul_one,div_le_div_iff₀ hθ hc,one_mul,mul_comm]
    simpa only [mul_one] using (farCharge.region hβ hc le_rfl).mp h
  exact (one_div_pos.mpr hc).le

theorem fullProfile_integrable (hs : StripEntropy S M) (t : ℝ) :
    IntegrableOn (fullProfile S (exp t)) (Ioo 0 (π/2)) :=
  ((charge_integrable hs (exp t) (π/2)).const_mul 2).mono_measure
    (Measure.restrict_mono Ioo_subset_Ioc_self le_rfl)

theorem far_weight_integrable (hs : StripEntropy S M) (hc : 0 < c) (hβ : 0 < β) (t : ℝ) :
    IntegrableOn (fun θ => farCharge c β 1 θ * fullProfile S (exp t) θ) (Ioc 0 (π/2)) := by
  have hi := (charge_integrable hs (exp t) (π/2)).const_mul 2
  exact hi.bdd_mul (measurable_farCharge c β).aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Ioc).mono fun _ hθ => far_bound hc hβ hθ.1)

theorem far_integrable (hs : StripEntropy S M) (hc : 0 < c) (hβ : 0 < β) (a d : ℝ) :
    IntegrableOn (farLog S c β) (Icc a d) := by
  have hm : 0 ≤ M := (abs_nonneg _).trans (hs.site 0 ∅)
  refine Integrable.of_bound (far_measurable hs c β).aestronglyMeasurable
    ((1/c * (2*(exp d ^ 2 * (2*M)))) * volume.real (Ioo 0 (π/2))) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs'
  refine norm_setIntegral_le_of_norm_le_const measure_Ioo_lt_top fun θ hθ => ?_
  rw [norm_mul,Real.norm_eq_abs (fullProfile ..),fullProfile,abs_mul,abs_of_pos two_pos]
  refine mul_le_mul (far_bound hc hβ hθ.1) (mul_le_mul_of_nonneg_left ?_ zero_le_two)
    (mul_nonneg zero_le_two (abs_nonneg _)) (by positivity)
  exact (fullCharge_abs_le hs.site _ _).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (exp_pos _).le (exp_le_exp.mpr hs'.2) 2) (by positivity))

theorem far_interval (hs : StripEntropy S M) (hβ : β ∈ Ioc (0:ℝ) (1/1000000)) (x : ℝ) :
    IntegrableOn (farLog S (1/128) β) (Icc x (x+log 2)) :=
  far_integrable hs (by norm_num) hβ.1 x _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Straight.Side.Sector
end
