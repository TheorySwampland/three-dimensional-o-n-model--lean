module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Energy.Answer.Sequence
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Energy.Update

/-! A fixed exterior answer table leaves an interior resampling
unchanged. Summing the one-child charge over its outcomes restores
the full marginal for the error term. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Energy

open MeasureTheory StatisticalMechanics Finset Answer
open Stress.Fixed.Gap.Report (Test)
local notation "Ω" => SpinConfiguration 2

variable {β θ : ℝ} {D : Finset Site} {ι : Type} {μ : Measure Ω}
    {m : ι → Ω → Fin 2 → ℝ}

theorem Stable.table [Fintype ι] (hu : Stable β D μ)
    (hm : ∀ j i, Test (fun σ => θ * m j σ i) 1)
    (ho : ∀ j i, DependsOn (fun σ => θ * m j σ i) (D : Set Site)ᶜ)
    (y : ι → Bit) :
    Stable β D (tableWeight μ m θ y) := by
  classical
  rw [tableWeight_eq μ hm]
  have hb (σ : Ω) : |tableDensity m θ y σ| ≤ 1 := by
    rw [abs_of_nonneg (tableDensity_nonneg hm y σ),← sum_tableDensity m θ σ]
    exact single_le_sum (fun z _ => tableDensity_nonneg hm z σ) (mem_univ y)
  apply hu.weight ⟨measurable_tableDensity hm y,hb⟩ (tableDensity_nonneg hm y)
  intro σ τ he
  apply prod_congr rfl
  intro j _
  simp only [density,ho j (y j).1 he]

variable [DecidableEq ι] [IsFiniteMeasure μ] {a : ι} {J : Finset ι}
    {E f : Ω → ℝ} {r : ℝ} {L A C : Finset Site}

theorem branch (hu : Stable β D μ) (ha : a ∉ J)
    (hm : ∀ j i, Test (fun σ => θ * m j σ i) 1)
    (ho : ∀ j ∈ J, ∀ i, DependsOn (fun σ => θ * m j σ i) (D : Set Site)ᶜ)
    (hE : Integrable E μ)
    (he : ∀ (ρ : Measure Ω) [IsFiniteMeasure ρ], Stable β D ρ →
      benefit ρ (L ∪ A) f ≤ (1-r) * (∑ y : Bit, benefit (Answer.weight ρ (m a) θ y) L f) +
        r * benefit ρ (L ∪ C) f + ∫ σ, E σ ∂ρ) :
    tableBenefit μ (L ∪ A) f (fun j : J => m j) θ ≤
      (1-r) * tableBenefit μ L f (fun j : ↑(insert a J) => m j) θ +
        r * tableBenefit μ (L ∪ C) f (fun j : J => m j) θ + ∫ σ, E σ ∂μ := by
  let n := fun j : J => m j
  have hn : ∀ j i, Test (fun σ => θ * n j σ i) 1 := fun j => hm j
  let ρ := tableWeight μ n θ
  have hsum : (∫ σ, E σ ∂μ) = ∑ y : J → Bit, ∫ σ, E σ ∂ρ y :=
    (congrArg (fun w : Measure Ω => ∫ σ, E σ ∂w) (sum_tableWeight μ hn).symm).trans
      (integral_finsetSum_measure fun y _ => hE.mono_measure (tableWeight_le μ n θ y))
  have hnew : tableBenefit μ L f (fun j : ↑(insert a J) => m j) θ =
      ∑ y : J → Bit, ∑ z : Bit, benefit (Answer.weight (ρ y) (m a) θ z) L f := by
    have h := tableBenefit_insert_sub μ L f ha hm
    rw [sum_sub_distrib] at h
    exact sub_left_injective h
  rw [hnew,hsum]
  unfold tableBenefit
  rw [mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
  exact sum_le_sum fun y _ => he (ρ y) (hu.table hn (fun j => ho j j.property) y)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Energy
