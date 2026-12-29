module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Energy.Answer.Table

/-! Splitting a disjoint table into prior and later answers preserves
both its product likelihood and the sum of its prediction benefits. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Energy.Answer

open MeasureTheory
open Stress.Fixed.Gap.Report (Test)
local notation "Ω" => SpinConfiguration 2

variable {ι : Type} [DecidableEq ι] {J H : Finset ι} {m : ι → Ω → Fin 2 → ℝ} {θ : ℝ}

theorem tableDensity_union (h : Disjoint J H) (m : ι → Ω → Fin 2 → ℝ) (θ : ℝ)
    (y : J → Bit) (z : H → Bit) (σ : Ω) :
    tableDensity (fun j : ↑(J ∪ H) => m j) θ (Equiv.piFinsetUnion (fun _ => Bit) h (y,z)) σ =
      tableDensity (fun j : J => m j) θ y σ * tableDensity (fun j : H => m j) θ z σ := by
  unfold tableDensity
  rw [← (Equiv.Finset.union J H h).prod_comp, Fintype.prod_sum_type]
  congr 1
  · refine Finset.prod_congr rfl fun j _ => ?_
    simp only [Equiv.Finset.union_inl, Equiv.piFinsetUnion_left _ h j.property]
  · refine Finset.prod_congr rfl fun j _ => ?_
    simp only [Equiv.Finset.union_inr, Equiv.piFinsetUnion_right _ h j.property]

theorem tableWeight_union (μ : Measure Ω) (h : Disjoint J H)
    (hm : ∀ j i, Test (fun σ => θ * m j σ i) 1)
    (y : J → Bit) (z : H → Bit) :
    tableWeight μ (fun j : ↑(J ∪ H) => m j) θ (Equiv.piFinsetUnion (fun _ => Bit) h (y,z)) =
      tableWeight (tableWeight μ (fun j : J => m j) θ y) (fun j : H => m j) θ z := by
  rw [tableWeight_eq μ (fun j : ↑(J ∪ H) => hm j)
      (Equiv.piFinsetUnion (fun _ => Bit) h (y,z)),
    tableWeight_eq _ (fun j : H => hm j) z, tableWeight_eq μ (fun j : J => hm j) y,
    ← withDensity_mul μ
      (measurable_tableDensity (fun j : J => hm j) y).ennreal_ofReal
      (measurable_tableDensity (fun j : H => hm j) z).ennreal_ofReal]
  congr 1
  funext σ
  rw [tableDensity_union, Pi.mul_apply, ENNReal.ofReal_mul
    (tableDensity_nonneg (fun j : J => hm j) y σ)]

private theorem benefit_congr {μ ν : Measure Ω} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : μ = ν) (L : Finset Site) (f : Ω → ℝ) : benefit μ L f = benefit ν L f := by
  subst ν
  rfl

theorem tableBenefit_union (μ : Measure Ω) [IsFiniteMeasure μ] (L : Finset Site)
    (f : Ω → ℝ) (h : Disjoint J H)
    (hm : ∀ j i, Test (fun σ => θ * m j σ i) 1) :
    tableBenefit μ L f (fun j : ↑(J ∪ H) => m j) θ =
      ∑ y : J → Bit, tableBenefit (tableWeight μ (fun j : J => m j) θ y) L f
        (fun j : H => m j) θ := by
  simp only [tableBenefit]
  rw [← (Equiv.piFinsetUnion (fun _ => Bit) h).sum_comp, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ =>
    benefit_congr (tableWeight_union μ h hm y z) L f

theorem tableBenefit_union_sub (μ : Measure Ω) [IsFiniteMeasure μ] (L : Finset Site)
    (f : Ω → ℝ) (h : Disjoint J H)
    (hm : ∀ j i, Test (fun σ => θ * m j σ i) 1) :
    tableBenefit μ L f (fun j : ↑(J ∪ H) => m j) θ - tableBenefit μ L f (fun j : J => m j) θ =
      ∑ y : J → Bit,
        (tableBenefit (tableWeight μ (fun j : J => m j) θ y) L f (fun j : H => m j) θ -
          benefit (tableWeight μ (fun j : J => m j) θ y) L f) := by
  rw [tableBenefit_union μ L f h hm, Finset.sum_sub_distrib]
  rfl

omit [DecidableEq ι] in
theorem tableWeight_singleton (μ : Measure Ω) (m : ι → Ω → Fin 2 → ℝ) (θ : ℝ) (a : ι)
    (y : ↑({a} : Finset ι) → Bit) :
    tableWeight μ (fun j : ↑({a} : Finset ι) => m j) θ y =
      weight μ (m a) θ (y ⟨a, Finset.mem_singleton_self a⟩) := by
  let : Unique ↑({a} : Finset ι) :=
    ⟨⟨⟨a, Finset.mem_singleton_self a⟩⟩, fun j => Subtype.ext (Finset.mem_singleton.mp j.property)⟩
  simp only [tableWeight, weight, Fintype.prod_unique]
  rfl

theorem tableBenefit_singleton (μ : Measure Ω) [IsFiniteMeasure μ] (L : Finset Site)
    (f : Ω → ℝ) (m : ι → Ω → Fin 2 → ℝ) (θ : ℝ) (a : ι) :
    tableBenefit μ L f (fun j : ↑({a} : Finset ι) => m j) θ =
      ∑ b : Bit, benefit (weight μ (m a) θ b) L f := by
  let : Unique ↑({a} : Finset ι) :=
    ⟨⟨⟨a, Finset.mem_singleton_self a⟩⟩, fun j => Subtype.ext (Finset.mem_singleton.mp j.property)⟩
  rw [tableBenefit, ← (Equiv.funUnique ↑({a} : Finset ι) Bit).symm.sum_comp]
  exact Finset.sum_congr rfl fun b _ =>
    benefit_congr (tableWeight_singleton μ m θ a ((Equiv.funUnique ↑({a} : Finset ι) Bit).symm b))
      L f

theorem tableBenefit_insert_sub (μ : Measure Ω) [IsFiniteMeasure μ] (L : Finset Site)
    (f : Ω → ℝ) {a : ι} (ha : a ∉ J) (hm : ∀ j i, Test (fun σ => θ * m j σ i) 1) :
    tableBenefit μ L f (fun j : ↑(insert a J) => m j) θ -
        tableBenefit μ L f (fun j : J => m j) θ =
      ∑ y : J → Bit,
        ((∑ b : Bit, benefit (weight (tableWeight μ (fun j : J => m j) θ y) (m a) θ b) L f) -
          benefit (tableWeight μ (fun j : J => m j) θ y) L f) := by
  have he : J ∪ {a} = insert a J := by
    rw [Finset.union_comm, Finset.singleton_union]
  rw [← he, tableBenefit_union_sub μ L f (Finset.disjoint_singleton_right.mpr ha) hm]
  simp_rw [tableBenefit_singleton]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Energy.Answer
end
