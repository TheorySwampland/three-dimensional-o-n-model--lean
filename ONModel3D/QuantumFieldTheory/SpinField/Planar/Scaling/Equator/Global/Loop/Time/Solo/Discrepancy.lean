module

public import UniqueCFT.Selection.PotentialSectorBudget
public import UniqueCFT.Entropy.Repair.Isolated
public import UniqueCFT.Entropy.Inner.Parameter
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Recover the isolated wedge discrepancy by keeping the straight
charge on the same angular interval. The simple volume bound also
controls the error on each finite logarithmic window. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Solo

open MeasureTheory Set Real
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep

open UniqueCFT.Selection.WingMotion (discrepancy arc discrepancy_eq charge_le_arc arc_integrable
  charge_integrable)

variable {S : Finset Sweep.Site → ℝ} {M r β : ℝ}

theorem measurable_soloError (h : StripEntropy S M) {Ω : Type*} [MeasurableSpace Ω]
    {ρ b : Ω → ℝ} (hr : Measurable ρ) (hb : Measurable b) :
    Measurable (fun x => Shoulder.soloError S (ρ x) (b x)) := by
  let A := {p : Ω × ℝ | p.2 ∈ Ioc 0 (b p.1/2)}
  let F := fun p : Ω × ℝ => arc S (ρ p.1) (b p.1) p.2 - Inner.fullCharge S (ρ p.1) p.2
  have hm : Measurable (fun p : Ω × ℝ => ρ p.1) := hr.comp measurable_fst
  have hn : Measurable (fun p : Ω × ℝ => b p.1) := hb.comp measurable_fst
  have ha : MeasurableSet A := (measurableSet_lt measurable_const measurable_snd).inter
    (measurableSet_le measurable_snd (hn.div_const 2))
  have hy : Measurable (fun p : Ω × ℝ => Shoulder.rise (ρ p.1) p.2) :=
    hm.mul (measurable_const.sub (measurable_cos.comp measurable_snd))
  have hi : Measurable (fun p : Ω × ℝ => Shoulder.isolated S (ρ p.1) (b p.1) p.2) :=
    ((rootMean_antitone h.submod h.site).measurable.comp hm).sub
      (TwoSided.measurable_pressure S (Shoulder.measurable_left hm hn)
        (Shoulder.measurable_point hm hn hy).neg)
  have hmF : Measurable F :=
    ((measurable_sin.comp measurable_snd).mul ((hm.pow_const (2:ℕ)).mul hi)).sub
      (Inner.measurable_fullCharge_params h hm measurable_snd)
  unfold Shoulder.soloError
  simp_rw [← integral_indicator measurableSet_Ioc]
  have hiF : Measurable (Function.uncurry (fun x θ => A.indicator F (x,θ))) := hmF.indicator ha
  exact hiF.stronglyMeasurable.integral_prod_right.measurable

theorem discrepancy_le (h : StripEntropy S M) (hf : Inner.FlipInvariant S)
    (he : ExteriorDecay S) (hs : 0 < r) (hb : β ∈ Ioc (0:ℝ) (1/16)) :
    discrepancy S r β ≤ Shoulder.soloError S r (β/2) := by
  have hp : β ∈ Ioo 0 π := ⟨hb.1,by linarith only [hb.2,pi_gt_three]⟩
  rw [discrepancy_eq h hb.1,Shoulder.soloError,show β/2/2 = β/4 by ring]
  erw [integral_sub (arc_integrable h r (β/2) (T := β/4) (by linarith only [hb.1]))
      (charge_integrable h r _)]
  exact sub_le_sub_left (charge_le_arc h he hf hs hp) _

theorem abs_soloError (h : StripEntropy S M) (r : ℝ) {β : ℝ} (hb : β ≤ 1) :
    |Shoulder.soloError S r β| ≤ 8*(|M|+1)*r^2 := by
  have hm : 0 ≤ M := (abs_nonneg _).trans (h.site 0 ∅)
  have hv : volume.real (Ioc 0 (β/2)) ≤ 1 := by
    rw [Real.volume_real_Ioc,sub_zero]
    exact max_le (by linarith) zero_le_one
  rw [Shoulder.soloError,← Real.norm_eq_abs]
  refine (norm_setIntegral_le_of_norm_le_const (C := r^2*(4*M)) measure_Ioc_lt_top ?_).trans ?_
  · intro θ _
    rw [Real.norm_eq_abs]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg (sq_nonneg r)]
    have hi : |Shoulder.isolated S r β θ| ≤ M+M :=
      (abs_sub _ _).trans (add_le_add (rootMean_abs_le h.site _) (TwoSided.pressure_bound h.site _ _))
    have hl := (mul_le_of_le_one_left (mul_nonneg (sq_nonneg r) (abs_nonneg _))
      (abs_sin_le_one θ)).trans (mul_le_mul_of_nonneg_left hi (sq_nonneg r))
    exact (add_le_add hl (Inner.fullCharge_abs_le h.site _ _)).trans_eq (by ring)
  refine (mul_le_of_le_one_right (by positivity) hv).trans ?_
  rw [mul_comm (r^2)]
  exact mul_le_mul_of_nonneg_right (by linarith only [hm,le_abs_self M]) (sq_nonneg _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Solo
