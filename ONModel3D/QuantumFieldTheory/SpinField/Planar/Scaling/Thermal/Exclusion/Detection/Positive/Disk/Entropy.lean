module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Redraw
public import Mathlib.InformationTheory.KullbackLeibler.Basic

/-! A single rare-event inequality converts an upper bound on
relative entropy into uniform absolute continuity of probabilities. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk

open Filter MeasureTheory StatisticalMechanics PhaseDiagram Function
open scoped Classical InnerProductSpace Topology
open Wall (Observable vacuum)
open Transfer (plane)
open Rank (Patch element coord bottom)
open FixedCenter.Large.Projection (lift inner_lift)

variable {h : ℕ}

namespace Gibbs

open InformationTheory
open scoped ENNReal

theorem entropy_scalar (t : ℝ) {y : ℝ} (hy : 0 ≤ y) :
    t*y ≤ klFun y + Real.exp t := by
  rcases hy.eq_or_lt with h | h
  · rw [← h,mul_zero]
    exact add_nonneg (klFun_nonneg le_rfl) (Real.exp_pos _).le
  have ha := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (t - Real.log y)) h.le
  rw [Real.exp_sub,Real.exp_log h,div_mul_cancel₀ _ h.ne'] at ha
  rw [klFun]
  linarith only [ha]

variable {A : Type*} [MeasurableSpace A] {μ ν : Measure A}
  [IsFiniteMeasure μ] [IsFiniteMeasure ν]

theorem event_cost (hc : klDiv μ ν ≠ ∞) (s : Set A) (t : ℝ) :
    t * μ.real s ≤ (klDiv μ ν).toReal + Real.exp t * ν.real s := by
  obtain ⟨ha,hi⟩ := klDiv_ne_top_iff.mp hc
  let f := fun x => (μ.rnDeriv ν x).toReal
  have hf : Integrable f ν := by unfold f; fun_prop
  have hg : Integrable (fun x => klFun (f x)) ν := (integrable_klFun_rnDeriv_iff ha).mpr hi
  have he : (∫ x in s, t * f x ∂ν) ≤ ∫ x in s, klFun (f x) + Real.exp t ∂ν :=
    integral_mono (hf.restrict.const_mul t) (hg.restrict.add (integrable_const _))
      fun x => entropy_scalar t ENNReal.toReal_nonneg
  rw [integral_const_mul,integral_add hg.restrict (integrable_const _),
    setIntegral_const,smul_eq_mul,mul_comm (ν.real s)] at he
  rw [← Measure.setIntegral_toReal_rnDeriv ha s,toReal_klDiv_eq_integral_klFun ha]
  exact he.trans (add_le_add (setIntegral_le_integral hg
    (.of_forall fun _ => klFun_nonneg ENNReal.toReal_nonneg)) le_rfl)

theorem event_rare {C ε : ℝ} (hC : 0 ≤ C) (he : 0 < ε) (hc : klDiv μ ν ≤ ENNReal.ofReal C)
    {s : Set A} (hs : ν.real s ≤ Real.exp (-((C+1)/ε))) : μ.real s ≤ ε := by
  let t := (C+1)/ε
  have ht : 0 < t := by unfold t; positivity
  have h := event_cost (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hc) s t
  have hk := ENNReal.toReal_mono ENNReal.ofReal_ne_top hc
  rw [ENNReal.toReal_ofReal hC] at hk
  have hu : Real.exp t * ν.real s ≤ 1 := by
    refine (mul_le_mul_of_nonneg_left hs (Real.exp_pos t).le).trans_eq ?_
    rw [← Real.exp_add,show t + -((C+1)/ε) = 0 from add_neg_cancel _,Real.exp_zero]
  exact le_of_mul_le_mul_left (h.trans ((add_le_add hk hu).trans_eq
    (div_mul_cancel₀ _ he.ne').symm)) ht

end Gibbs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk
end
