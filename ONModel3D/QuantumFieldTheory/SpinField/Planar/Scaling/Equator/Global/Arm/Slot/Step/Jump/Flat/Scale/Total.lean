module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Scale.Total.Average
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! A height average on a straight ray is the signed mean at the
rescaled length. This holds for every fixed lower angle, before
removing the small-angle cutoff. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Scale.Total

open MeasureTheory Filter Real Set
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open TwoSided Shoulder.Corner
open Incidence (W)

variable {S : Finset Sweep.Site → ℝ} {M K A B b k H T t p P N : ℝ}

def average (S : Finset Sweep.Site → ℝ) (A P b t : ℝ) :=
  Shift.mean (fun n l => Pose.H S b (b*A) n t l) A (P/sin b)

theorem measurable_average (S : Finset Sweep.Site → ℝ) (A P : ℝ) :
    Measurable (Function.uncurry (average S A P)) := by
  have hn : Measurable (fun w : ℝ × ℝ => P / sin w.1) :=
    measurable_const.div (continuous_sin.measurable.comp measurable_fst)
  have ht := Scale.Measure.mean S A measurable_fst measurable_snd hn
  exact ht

private theorem stretch (hp : 0 < P) {s : ℝ} (hs : 0 < s) (F : ℝ → ℝ) :
    (∫ H in Ioo P (2*P), F (H/s)) / P = (∫ n in (P/s)..(2*(P/s)), F n) / (P/s) := by
  have h := intervalIntegral.integral_comp_mul_right (a := P) (b := 2*P) F (inv_pos.mpr hs).ne'
  rw [intervalIntegral.integral_of_le (by linarith only [hp] : P ≤ 2*P),
    ← setIntegral_congr_set Ioo_ae_eq_Ioc,inv_inv,smul_eq_mul,
    mul_assoc 2 P s⁻¹,← div_eq_mul_inv] at h
  simp only [← div_eq_mul_inv] at h
  rw [h]
  field_simp

theorem mean_eq (hp : 0 < P) (hb : b ∈ Ioo 0 (π/2))
    (S : Finset Sweep.Site → ℝ) (A t : ℝ) :
    (∫ y in Ioo P (2*P), correction S A y b t) / P = average S A P b t :=
  stretch hp (acute_sine hb) (fun n => shift S A b n t)

theorem bound (hs : StripEntropy S M) (hf : Inner.FlipInvariant S)
    (he : ExteriorDecay S) (hK : 0 ≤ K) (hh : Step.HalfBound S K)
    (ha : 0 < A) (hH : 0 < H) (hk : k ∈ Ioc (0:ℝ) (1/100))
    (hp : p ∈ Ioo 0 k) (hctl : Fee.Control S A B) (hP : H ≤ P) (hu : 10*A ≤ P) :
    cost S A H k ≤ A * (4 * sin p * Erase.tail S 0) + 22 * √k * B +
      10 * ∫ b in Ioo p k, ∫ t in Ioo (1/10:ℝ) (1/5), average S A P b t := by
  refine (heights hs hf he hK hh ha hH hk hp hctl hP hu).trans_eq ?_
  congr 2
  refine setIntegral_congr_fun measurableSet_Ioo fun b hb => ?_
  exact integral_congr_ae (.of_forall fun t => mean_eq (hH.trans_le hP)
    ⟨hp.1.trans hb.1,hb.2.trans (Near.acute hk).2⟩ S A t)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Scale.Total
end
