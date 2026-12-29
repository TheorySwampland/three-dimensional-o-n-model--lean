module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Lattice.Trig
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Replica.Matching.Definition

/-! # Weighted continuous words on moving lattice sites

The site tables form a countable set, including tables with repeated
sites. This gives strong measurability without any topology on the
space of charges. All word norms are at most one. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Lattice

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Thermal.Infrared.Replica.Matching (charge)

variable {X : Type} [MeasurableSpace X] {μ : Measure X} {m n : ℕ}
    {a : X → Fin m → Site} {b : X → Fin n → Site} {w : X → ℝ}

private theorem table_measurable {A E : Type} [MeasurableSpace A] [Countable A]
    [MeasurableSingletonClass A] [NormedAddCommGroup E]
    {f : X → A} (hf : Measurable f) (g : A → E) :
    StronglyMeasurable (g ∘ f) := by
  let _ : MeasurableSpace E := borel E
  let _ : BorelSpace E := ⟨rfl⟩
  exact stronglyMeasurable_iff_measurable_separable.mpr
    ⟨(measurable_of_countable g).comp hf,
      (Set.countable_range g).isSeparable.mono (Set.range_comp_subset_range _ _)⟩

private theorem weighted_table {A E : Type} [MeasurableSpace A] [Countable A]
    [MeasurableSingletonClass A] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : X → A} (hf : Measurable f) (hw : Integrable w μ) (g : A → E)
    (hg : ∀ z, ‖g z‖ ≤ 1) : Integrable (fun x => w x • g (f x)) μ := by
  have hs := table_measurable hf g
  refine hw.norm.mono' (hw.aestronglyMeasurable.smul hs.aestronglyMeasurable)
    (.of_forall fun x => ?_)
  rw [norm_smul]
  exact mul_le_of_le_one_right (norm_nonneg _) (hg _)

theorem signed_words (q : Fin m → Bool) (r : Fin n → Bool) (ha : Measurable a)
    (hb : Measurable b) :
    AEStronglyMeasurable (fun x => tensor (test (charge q (a x))) (test (charge r (b x)))) μ := by
  let g := fun z : (Fin m → Site) × (Fin n → Site) =>
    tensor (test (charge q z.1)) (test (charge r z.2))
  exact (table_measurable (ha.prodMk hb) g).aestronglyMeasurable

private theorem tensor_test_le (p q : XY.Charge Site) :
    ‖tensor (test p) (test q)‖ ≤ 1 :=
  (tensor_norm _ _).trans
    ((mul_le_of_le_one_right (norm_nonneg _) (test_norm q)).trans (test_norm p))

theorem words (q : Fin m → Bool) (r : Fin n → Bool) (ha : Measurable a)
    (hb : Measurable b) (hw : Integrable w μ) :
    Integrable (fun x => w x • tensor (test (charge q (a x))) (test (charge r (b x)))) μ :=
  weighted_table (ha.prodMk hb) hw
    (fun z => tensor (test (charge q z.1)) (test (charge r z.2))) fun _ => tensor_test_le _ _

theorem one_word (q : Fin m → Bool) (ha : Measurable a) (hw : Integrable w μ) :
    Integrable (fun x => w x • test (charge q (a x))) μ :=
  weighted_table ha hw (fun z => test (charge q z)) fun _ => test_norm _

theorem one_square (q : Fin m → Bool) (ha : Measurable a) (hw : Integrable w μ) :
    Integrable (fun x => w x • test (charge q (a x) * charge q (a x))) μ :=
  weighted_table ha hw (fun z => test (charge q z * charge q z)) fun _ => test_norm _

theorem two_product (q : Fin m → Bool) (r : Fin n → Bool) (ha : Measurable a)
    (hb : Measurable b) (hw : Integrable w μ) :
    Integrable (fun x => w x • tensor (test (charge q (a x) * charge r (b x)))
      (test (charge q (a x) / charge r (b x)))) μ :=
  weighted_table (ha.prodMk hb) hw (fun z =>
    tensor (test (charge q z.1 * charge r z.2)) (test (charge q z.1 / charge r z.2)))
    fun _ => tensor_test_le _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Lattice
end
