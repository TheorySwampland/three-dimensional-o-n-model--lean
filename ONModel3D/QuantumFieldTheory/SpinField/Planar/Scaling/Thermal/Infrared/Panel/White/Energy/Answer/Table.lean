module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Energy.Answer
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! A finite table of magnetic replies is generated with independent
coordinates and signs conditional on the spin configuration. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Energy.Answer

open MeasureTheory
open Stress.Fixed.Gap.Report (Test)
local notation "Ω" => SpinConfiguration 2

variable {ι : Type} [Fintype ι] {m : ι → Ω → Fin 2 → ℝ} {θ : ℝ}

def tableDensity (m : ι → Ω → Fin 2 → ℝ) (θ : ℝ) (y : ι → Bit) (σ : Ω) : ℝ :=
  ∏ j, density (m j) θ (y j) σ

theorem measurable_tableDensity (hm : ∀ j i, Test (fun σ => θ * m j σ i) 1) (y : ι → Bit) :
    Measurable (tableDensity m θ y) :=
  Finset.measurable_prod _ fun j _ => (density_test (hm j) (y j)).1

theorem tableDensity_nonneg (hm : ∀ j i, Test (fun σ => θ * m j σ i) 1)
    (y : ι → Bit) (σ : Ω) : 0 ≤ tableDensity m θ y σ :=
  Finset.prod_nonneg fun j _ => (density_bounds (fun i => (hm j i).2 σ) (y j)).1

theorem sum_tableDensity [DecidableEq ι] (m : ι → Ω → Fin 2 → ℝ) (θ : ℝ) (σ : Ω) :
    ∑ y : ι → Bit, tableDensity m θ y σ = 1 := by
  unfold tableDensity
  rw [← Fintype.prod_sum (κ := fun _ => Bit) (fun j y => density (m j) θ y σ)]
  simp only [sum_density, Finset.prod_const_one]

def tableWeight (μ : Measure Ω) (m : ι → Ω → Fin 2 → ℝ) (θ : ℝ) (y : ι → Bit) : Measure Ω :=
  μ.withDensity (fun σ => ∏ j, ENNReal.ofReal (min (density (m j) θ (y j) σ) 1))

theorem tableWeight_le (μ : Measure Ω) (m : ι → Ω → Fin 2 → ℝ) (θ : ℝ) (y : ι → Bit) :
    tableWeight μ m θ y ≤ μ := by
  calc
    tableWeight μ m θ y ≤ μ.withDensity 1 := by
      apply withDensity_mono
      exact ae_of_all _ fun σ => Finset.prod_le_one fun j _ => by
        simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal (min_le_right
          (density (m j) θ (y j) σ) 1)
    _ = μ := withDensity_one

instance (μ : Measure Ω) [IsFiniteMeasure μ] (m : ι → Ω → Fin 2 → ℝ) (θ : ℝ) (y : ι → Bit) :
    IsFiniteMeasure (tableWeight μ m θ y) :=
  isFiniteMeasure_of_le μ (tableWeight_le μ m θ y)

theorem tableWeight_eq (μ : Measure Ω) (hm : ∀ j i, Test (fun σ => θ * m j σ i) 1)
    (y : ι → Bit) :
    tableWeight μ m θ y = μ.withDensity (fun σ => ENNReal.ofReal (tableDensity m θ y σ)) := by
  unfold tableWeight tableDensity
  congr 1
  funext σ
  rw [ENNReal.ofReal_prod_of_nonneg fun j _ => (density_bounds
    (fun i => (hm j i).2 σ) (y j)).1]
  exact Finset.prod_congr rfl fun j _ => congrArg ENNReal.ofReal
    (min_eq_left ((density_bounds (fun i => (hm j i).2 σ) (y j)).2.trans (by norm_num)))

theorem integral_tableWeight (μ : Measure Ω) (hm : ∀ j i, Test (fun σ => θ * m j σ i) 1)
    (y : ι → Bit) (u : Ω → ℝ) :
    (∫ σ, u σ ∂tableWeight μ m θ y) = ∫ σ, tableDensity m θ y σ * u σ ∂μ := by
  rw [tableWeight_eq μ hm y, integral_withDensity_eq_integral_toReal_smul
    (measurable_tableDensity hm y).ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [smul_eq_mul, ENNReal.toReal_ofReal (tableDensity_nonneg hm y _)]

variable [DecidableEq ι]

theorem sum_tableWeight (μ : Measure Ω) (hm : ∀ j i, Test (fun σ => θ * m j σ i) 1) :
    ∑ y : ι → Bit, tableWeight μ m θ y = μ := by
  ext1 s hs
  rw [← Measure.sum_fintype, Measure.sum_apply _ hs, tsum_fintype]
  simp_rw [tableWeight_eq μ hm, withDensity_apply _ hs]
  rw [← lintegral_finsetSum _ fun y _ => (measurable_tableDensity hm y).ennreal_ofReal]
  simp_rw [← ENNReal.ofReal_sum_of_nonneg (fun y _ => tableDensity_nonneg hm y _),
    sum_tableDensity, ENNReal.ofReal_one, lintegral_one, Measure.restrict_apply_univ]

def tableBenefit (μ : Measure Ω) [IsFiniteMeasure μ] (L : Finset Site) (f : Ω → ℝ)
    (m : ι → Ω → Fin 2 → ℝ) (θ : ℝ) : ℝ :=
  ∑ y : ι → Bit, benefit (tableWeight μ m θ y) L f

theorem tableBenefit_empty [IsEmpty ι] (μ : Measure Ω) [IsFiniteMeasure μ]
    (L : Finset Site) (f : Ω → ℝ) (m : ι → Ω → Fin 2 → ℝ) (θ : ℝ) :
    tableBenefit μ L f m θ = benefit μ L f := by
  have : Unique (ι → Bit) := ⟨⟨isEmptyElim⟩, fun _ => funext isEmptyElim⟩
  simp [tableBenefit, tableWeight]

theorem tableBenefit_le (μ : Measure Ω) [IsFiniteMeasure μ] (L : Finset Site)
    {f : Ω → ℝ} (hf : Test f 1) (hm : ∀ j i, Test (fun σ => θ * m j σ i) 1) :
    tableBenefit μ L f m θ ≤ μ.real Set.univ := by
  refine (Finset.sum_le_sum fun y _ => benefit_le (tableWeight μ m θ y) L hf).trans_eq ?_
  calc
    (∑ y : ι → Bit, (tableWeight μ m θ y).real Set.univ) =
        ((∑ y : ι → Bit, tableWeight μ m θ y) Set.univ).toReal := by
      rw [← Measure.sum_fintype, Measure.sum_apply _ MeasurableSet.univ, tsum_fintype,
        ENNReal.toReal_sum (fun y _ => measure_ne_top (tableWeight μ m θ y) Set.univ)]
      rfl
    _ = μ.real Set.univ := by rw [sum_tableWeight μ hm]; rfl

theorem benefit_le_tableBenefit (μ : Measure Ω) [IsFiniteMeasure μ] (L : Finset Site)
    {f : Ω → ℝ} (hf : Test f 1) (hm : ∀ j i, Test (fun σ => θ * m j σ i) 1) :
    benefit μ L f ≤ tableBenefit μ L f m θ := by
  let z := predict μ L f
  have hz : Test z 1 := predict_test μ L hf
  rw [← utility_self μ L hf]
  change utility μ f z ≤ _
  have hu (y : ι → Bit) : Integrable (fun σ => 2 * f σ * z σ - z σ^2)
      (tableWeight μ m θ y) := by
    simpa only [mul_assoc, sq] using
      (((hf.mul hz).integrable (tableWeight μ m θ y)).const_mul 2).sub'
        ((hz.mul hz).integrable (tableWeight μ m θ y))
  have hsum : utility μ f z = ∑ y : ι → Bit, utility (tableWeight μ m θ y) f z := by
    unfold utility
    exact (congrArg (fun ν : Measure Ω => ∫ σ, 2 * f σ * z σ - z σ^2 ∂ν)
      (sum_tableWeight μ hm).symm).trans (integral_finsetSum_measure fun y _ => hu y)
  rw [hsum]
  exact Finset.sum_le_sum fun y _ => best (tableWeight μ m θ y) hf hz (predict_local μ L f)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Energy.Answer
end
