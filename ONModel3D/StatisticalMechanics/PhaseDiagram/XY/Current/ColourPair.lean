module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.LimitMoment
public import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
import Mathlib.MeasureTheory.Integral.Prod

/-! Independent red and blue currents on the whole lattice. The red-minus-blue
count at the three positive bonds is the signed quantity in the energy
identity. Its vanishing in expectation is left for the orbit argument. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

open Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace XY

open scoped ComplexConjugate

namespace Current

variable {β : ℝ}

abbrev TwoCounts := Counts × Counts

def pairLaw (hβ : 0 ≤ β) : ProbabilityMeasure TwoCounts :=
  (limitLaw .red hβ).prod (limitLaw .blue hβ)

def shiftPair (x : Site) : TwoCounts → TwoCounts :=
  Prod.map (shiftCounts x) (shiftCounts x)

theorem pairLaw_stationary (hβ : 0 ≤ β) (x : Site) :
    MeasurePreserving (shiftPair x) (pairLaw hβ).toMeasure (pairLaw hβ).toMeasure :=
  (limitLaw_stationary .red hβ x).prod (limitLaw_stationary .blue hβ x)

theorem pairLaw_divergence (hβ : 0 ≤ β) :
    ∀ᵐ p ∂(pairLaw hβ).toMeasure, ∀ x, divergence p.1 x = 0 ∧ divergence p.2 x = 0 := by
  have hr : MeasurePreserving Prod.fst (pairLaw hβ).toMeasure (limitLaw .red hβ).toMeasure :=
    measurePreserving_fst
  have hb : MeasurePreserving Prod.snd (pairLaw hβ).toMeasure (limitLaw .blue hβ).toMeasure :=
    measurePreserving_snd
  filter_upwards [hr.quasiMeasurePreserving.ae (limitLaw_divergence .red hβ),
    hb.quasiMeasurePreserving.ae (limitLaw_divergence .blue hβ)] with p h₁ h₂ x
  exact ⟨h₁ x,h₂ x⟩

def bondExcess (e : LatticeBond) (p : TwoCounts) : ℝ :=
  (count p.1 e : ℝ) - count p.2 e

def excess (x : Site) (p : TwoCounts) : ℝ := ∑ i : Fin 3, bondExcess (x,i) p

theorem measurable_bondExcess (e : LatticeBond) : Measurable (bondExcess e) := by
  unfold bondExcess count
  fun_prop

theorem measurable_excess (x : Site) : Measurable (excess x) :=
  Finset.measurable_fun_sum _ fun i _ => measurable_bondExcess (x,i)

theorem pairLaw_bondExcess (hβ : 0 ≤ β) (e : LatticeBond) :
    Integrable (bondExcess e) (pairLaw hβ).toMeasure ∧
      (∫ p, bondExcess e p ∂(pairLaw hβ).toMeasure) =
        β * (readings (plusState β) (bondValue 2 e) -
          readings (freeState β) (bondValue 2 e)) := by
  obtain ⟨hr,hr'⟩ := limitLaw_count .red hβ e
  obtain ⟨hb,hb'⟩ := limitLaw_count .blue hβ e
  have h₁ := hr.comp_fst (limitLaw .blue hβ).toMeasure
  have h₂ := hb.comp_snd (limitLaw .red hβ).toMeasure
  refine ⟨h₁.sub h₂,?_⟩
  unfold bondExcess
  rw [pairLaw,ProbabilityMeasure.toMeasure_prod,integral_sub h₁ h₂,
    integral_fun_fst (fun m => (count m e : ℝ)),integral_fun_snd (fun m => (count m e : ℝ)),
    probReal_univ,probReal_univ,one_smul,one_smul,hr',hb',mul_sub]
  rfl

theorem pairLaw_excess (hβ : 0 ≤ β) (x : Site) :
    Integrable (excess x) (pairLaw hβ).toMeasure ∧
      (∫ p, excess x p ∂(pairLaw hβ).toMeasure) =
        β * (meanBondSum (plusState β) - meanBondSum (freeState β)) := by
  have hi (i : Fin 3) := (pairLaw_bondExcess hβ (x,i)).1
  refine ⟨integrable_finsetSum _ (fun i _ => hi i),?_⟩
  unfold excess
  rw [integral_finsetSum _ (fun i _ => hi i),meanBondSum_eq (plus_stationary hβ) x,
    meanBondSum_eq (freeState_stationary hβ) x,← Finset.sum_sub_distrib,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => (pairLaw_bondExcess hβ (x,i)).2

theorem equal_energy_iff_excess (hβ : 0 < β) (x : Site) :
    meanBondSum (freeState β) = meanBondSum (plusState β) ↔
      (∫ p, excess x p ∂(pairLaw hβ.le).toMeasure) = 0 := by
  rw [(pairLaw_excess hβ.le x).2,mul_eq_zero,or_iff_right hβ.ne',sub_eq_zero,eq_comm]

end Current

end XY

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
end
