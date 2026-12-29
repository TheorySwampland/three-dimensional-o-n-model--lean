module

public import UniqueCFT.Selection.PotentialSectorBudget
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Sum the angular shells directly on a compact interval of logarithmic radii. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Straight.Side

open Filter MeasureTheory Set Real
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open UniqueCFT.Selection UniqueCFT.Selection.WingMotion
open UniqueCFT.Selection.FiniteArm

variable {S : Finset Sweep.Site → ℝ} {M β : ℝ}

theorem integrate {T a d L K r : ℝ} {E : ℝ → ℝ → ℝ}
    (hT : 0 ≤ T) (hr : 0 < r)
    (hm : Measurable (Function.uncurry E)) (hn : ∀ b ∈ Ioc 0 T, ∀ s, 0 ≤ E b s)
    (h : ∀ b ∈ Ioc 0 T, IntegrableOn (E b) (Icc a d) ∧
      (∫ s in Icc a d, E b s) ≤ b ^ r * L + b * K) :
    (∀ᵐ s ∂volume.restrict (Icc a d), IntegrableOn (fun b => 2 / b * E b s) (Ioc 0 T)) ∧
    IntegrableOn (Sector.sumError T E) (Icc a d) ∧
    (∫ s in Icc a d, Sector.sumError T E s) ≤ 2 / r * T ^ r * L + 2 * T * K := by
  let f (b s : ℝ) := 2 / b * E b s
  let g (b : ℝ) := 2 * b ^ (r-1) * L + 2 * K
  have hg₁ := ((integrable_power (by linarith only [hr] : -1 < r-1) hT).const_mul 2).mul_const L
  have hg₂ : IntegrableOn (fun _ => 2 * K) (Ioc 0 T) := integrable_const _
  have hg : IntegrableOn g (Ioc 0 T) := hg₁.add hg₂
  have hf : Measurable (Function.uncurry f) :=
    (measurable_const.div measurable_fst).mul hm
  have hi (b : ℝ) (hb : b ∈ Ioc 0 T) : IntegrableOn (f b) (Icc a d) :=
    (h b hb).1.const_mul (2/b)
  have hu (b : ℝ) (hb : b ∈ Ioc 0 T) : (∫ s in Icc a d, f b s) ≤ g b := by
    rw [show f b = fun s => 2 / b * E b s from rfl, integral_const_mul]
    refine (mul_le_mul_of_nonneg_left (h b hb).2 (div_pos two_pos hb.1).le).trans_eq ?_
    have hp := hb.1
    unfold g
    rw [rpow_sub_one hp.ne']
    field_simp
  have hj : Integrable (Function.uncurry f)
      ((volume.restrict (Ioc 0 T)).prod (volume.restrict (Icc a d))) := by
    apply (integrable_prod_iff hf.aestronglyMeasurable).mpr
    refine ⟨(ae_restrict_mem measurableSet_Ioc).mono hi,?_⟩
    apply hg.mono' hf.stronglyMeasurable.norm.integral_prod_right.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with b hb
    have hp (s : ℝ) : 0 ≤ f b s := mul_nonneg (div_pos two_pos hb.1).le (hn b hb s)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    simp only [Function.uncurry_apply_pair, Real.norm_of_nonneg (hp _)]
    exact hu b hb
  refine ⟨hj.prod_left_ae, hj.integral_prod_right, ?_⟩
  unfold Sector.sumError
  refine (integral_integral_swap hj).symm.le.trans ?_
  have hc : (∫ b in Ioc 0 T, g b) = 2 / r * T ^ r * L + 2 * T * K := by
    unfold g
    rw [integral_add hg₁ hg₂,integral_mul_const,integral_const_mul,
      integral_power (by linarith only [hr]) hT,sub_add_cancel,setIntegral_const,
      volume_real_Ioc,sub_zero,max_eq_left hT,smul_eq_mul]
    ring
  exact (integral_mono_ae hj.integral_prod_left hg
    ((ae_restrict_mem measurableSet_Ioc).mono hu)).trans_eq hc


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Straight.Side
end
