module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Dual.Definition
public import Mathlib.InformationTheory.KullbackLeibler.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Relative entropy of a pair under a product reference. Two
conditional normalizations turn any bounded joint test into two
marginal tests and a test against the product of the true marginals. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Dual

open MeasureTheory Finset UniqueCFT.Entropy

open InformationTheory
open scoped ENNReal

variable {X Y Ω : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Ω]

namespace Test

theorem value_le_kl (u : Test Ω) {P Q : Measure Ω} [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (h : klDiv Q P ≠ ⊤) :
    u.value P Q ≤ (klDiv Q P).toReal := by
  obtain ⟨ha, hi⟩ := klDiv_ne_top_iff.mp h
  have he := u.int_exp P
  have := isProbabilityMeasure_tilted he
  have hm := integral_llr_add_sub_measure_univ_nonneg
    (ha.trans (absolutelyContinuous_tilted he))
    (integrable_llr_tilted_right ha (u.integrable Q) hi he)
  rw [integral_llr_tilted_right ha (u.integrable Q) he hi, probReal_univ, probReal_univ] at hm
  rw [value, logMean, toReal_klDiv ha hi, probReal_univ, probReal_univ]
  linarith only [hm]

variable (u : Test (X × Y)) (A : Measure X) (B : Measure Y)
    [IsProbabilityMeasure A] [IsProbabilityMeasure B]

def first : Test X where
  f x := Real.log (∫ y, Real.exp (u.f (x, y)) ∂B)
  meas := (u.meas.exp.stronglyMeasurable.integral_prod_right' (ν := B)).measurable.log
  K := u.K
  bound x := (u.pull (Prod.mk x) (measurable_const.prodMk measurable_id)).mean_bound B

theorem exp_first (x : X) :
    Real.exp ((u.first B).f x) = ∫ y, Real.exp (u.f (x, y)) ∂B :=
  (u.pull (Prod.mk x) (measurable_const.prodMk measurable_id)).exp_mean B

theorem first_mean : (u.first B).logMean A = u.logMean (A.prod B) := by
  unfold logMean
  rw [integral_prod _ (u.int_exp (A.prod B))]
  exact congrArg Real.log (integral_congr_ae (ae_of_all _ (u.exp_first B)))

def rest : Test (X × Y) where
  f p := u.f p - (u.first B).f p.1
  meas := u.meas.sub ((u.first B).meas.comp measurable_fst)
  K := u.K + (u.first B).K
  bound p := (abs_sub _ _).trans (add_le_add (u.bound p) ((u.first B).bound p.1))

theorem exp_rest (x : X) : (∫ y, Real.exp ((u.rest B).f (x, y)) ∂B) = 1 := by
  simp only [rest, Real.exp_sub, integral_div]
  change (∫ y, Real.exp (u.f (x, y)) ∂B) / Real.exp ((u.first B).f x) = _
  rw [← u.exp_first B, div_self (Real.exp_ne_zero _)]

theorem rest_mean : (u.rest B).logMean (A.prod B) = 0 := by
  rw [logMean, integral_prod _ ((u.rest B).int_exp _)]
  simp only [u.exp_rest, integral_const, probReal_univ, one_smul, Real.log_one]

variable {Q : Measure (X × Y)} [IsProbabilityMeasure Q] {P : Measure X} [IsProbabilityMeasure P]

theorem split (h : MeasurePreserving Prod.fst Q P) :
    u.value (A.prod B) Q = (u.first B).value A P + (u.rest B).value (P.prod B) Q := by
  have he : (∫ z, (u.first B).f z.1 ∂Q) = ∫ x, (u.first B).f x ∂P := by
    rw [← integral_map h.measurable.aemeasurable (u.first B).meas.aestronglyMeasurable, h.map_eq]
  have hr : (∫ z, (u.rest B).f z ∂Q) = (∫ z, u.f z ∂Q) - ∫ x, (u.first B).f x ∂P := by
    rw [← he]
    change (∫ z, u.f z - (u.first B).f z.1 ∂Q) = _
    have hi : Integrable (fun z => (u.first B).f z.1) Q :=
      h.integrable_comp_of_integrable ((u.first B).integrable P)
    exact integral_sub (u.integrable Q) hi
  rw [value, value, value, u.first_mean, u.rest_mean, hr]
  ring

def turn : Test (Y × X) := u.pull Prod.swap measurable_swap

theorem turn_value (M : Measure (X × Y)) :
    u.turn.value (B.prod A) (M.map Prod.swap) = u.value (A.prod B) M := by
  have he : u.turn.logMean (B.prod A) = u.logMean (A.prod B) := by
    rw [logMean, logMean, ← integral_prod_swap]
    rfl
  rw [value, value, he, integral_map measurable_swap.aemeasurable u.turn.meas.aestronglyMeasurable]
  rfl

theorem pair {S : Measure Y} [IsProbabilityMeasure S]
    (hx : MeasurePreserving Prod.fst Q P) (hy : MeasurePreserving Prod.snd Q S)
    (h : klDiv Q (P.prod S) ≠ ⊤) :
    ∃ (v : Test X) (w : Test Y),
      u.value (A.prod B) Q ≤ v.value A P + w.value B S + (klDiv Q (P.prod S)).toReal := by
  have hp : IsProbabilityMeasure (Q.map Prod.swap) :=
    (Measure.isProbabilityMeasure_map_iff measurable_swap.aemeasurable).mpr inferInstance
  have hz : MeasurePreserving Prod.fst (Q.map Prod.swap) S := by
    refine ⟨measurable_fst, ?_⟩
    rw [Measure.map_map measurable_fst measurable_swap]
    exact hy.map_eq
  let z := (u.rest B).turn
  let r := (z.rest P).turn
  have hm : (z.rest P).value (S.prod P) (Q.map Prod.swap) ≤ (klDiv Q (P.prod S)).toReal :=
    (r.turn_value P S Q).trans_le (r.value_le_kl h)
  refine ⟨u.first B, z.first P, ?_⟩
  rw [u.split A B hx, ← (u.rest B).turn_value P B Q]
  change _ + z.value (B.prod P) (Q.map Prod.swap) ≤ _
  rw [z.split B P hz, ← add_assoc]
  exact add_le_add le_rfl hm

end Test

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Dual
end
