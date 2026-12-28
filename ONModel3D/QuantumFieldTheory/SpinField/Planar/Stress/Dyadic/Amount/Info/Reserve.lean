module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Info.Reach
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law.Animal

/-!
# A common reserve for every possible root

The full sample includes the reported values. It can be averaged
before or after posterior resampling. A different tree majorant is
constructed for each boundary block, with just one sum over the
possible starting blocks.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Probe

open MeasureTheory Critical NonGaussian Filter
open Gap.Report (Test)

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {r : Site → Ω → ℝ} {ε C : ℝ}

structure Samples (μ : Measure Ω) (r : Site → Ω → ℝ) (ε : ℝ) : Prop where
  measurable : ∀ i, Measurable (r i)
  range : ∀ i x, r i x ∈ Set.Icc 0 1
  separated : ∀ S : Finset Site, (S : Set Site).Pairwise (fun i j => 64 < ‖i-j‖) →
    (∫ x, ∏ i ∈ S, r i x ∂μ) ≤ ε ^ S.card

structure Reserve (μ : Measure Ω) (r : Site → Ω → ℝ) (O : Finset Site) (n : ℕ)
    (C : ℝ) (W : Ω → ℝ) : Prop where
  bounded : ∃ B, Test W B
  nonneg : ∀ x, 0 ≤ W x
  mean : (∫ x, W x ∂μ) ≤ O.card * (C * Real.exp (decay / 2 * n))
  pays : ∀ o ∈ O, ∀ S : Finset Site, S.card ≤ n → Animal.Rooted o S →
    ∀ x, Real.exp (2 * ∑ i ∈ S, r i x) ≤ W x

def Uniform (ε C : ℝ) : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {r},
    Samples μ r ε → ∀ (O : Finset Site) (n : ℕ), ∃ W, Reserve μ r O n C W

theorem uniform : ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ Uniform ε C := by
  obtain ⟨ε,C,hε,hC,h⟩ := Animal.majorant (half_pos decay_pos)
  refine ⟨ε,C,hε,hC,?_⟩
  intro Ω _ μ _ r hs O n
  choose F hm hp hb hi hroot using fun o : ↥O =>
    h μ r hs.measurable hs.range hs.separated o n
  choose B hB using hb
  have ht (o : ↥O) : Test (F o) (B o) :=
    ⟨hm o,fun x => (abs_of_nonneg (zero_le_one.trans (hp o x))).trans_le (hB o x)⟩
  refine ⟨fun x => ∑ o, F o x, ?_, fun x => Finset.sum_nonneg
    (fun o _ => zero_le_one.trans (hp o x)), ?_, ?_⟩
  · refine ⟨∑ o, B o,Finset.measurable_fun_sum _ (fun o _ => hm o), fun x => ?_⟩
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun o _ => (ht o).2 x)
  · rw [integral_finsetSum _ (fun o _ => (ht o).integrable μ)]
    exact (Finset.sum_le_card_nsmul _ _ _ (fun o _ => hi o)).trans_eq
      (by rw [Finset.card_univ,Fintype.card_coe,nsmul_eq_mul])
  · intro o ho S hS hr x
    exact (hroot ⟨o,ho⟩ S hS hr x).trans (Finset.single_le_sum
      (f := fun j => F j x) (fun j _ => zero_le_one.trans (hp j x))
      (Finset.mem_univ _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Probe
end
