module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Info.Reserve
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law.Animal.Except

/-!
# Permitting a fixed set of exceptional blocks

Only the separated product estimate is restricted to ordinary blocks.
The reserve still pays every actual score, including all exceptional
blocks visited by the exploration.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Probe

open MeasureTheory Critical NonGaussian Filter
open Gap.Report (Test)

structure Exceptions (ε C : ℝ) : Prop where
  small : 0 < ε
  positive : 0 < C
  covers : ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (r : Site → Ω → ℝ) (bad : Finset Site),
    (∀ i, Measurable (r i)) → (∀ i x, r i x ∈ Set.Icc 0 1) →
    (∀ S : Finset Site, (S : Set Site).Pairwise (fun i j => 64 < ‖i-j‖) → Disjoint S bad →
      (∫ x, ∏ i ∈ S, r i x ∂μ) ≤ ε ^ S.card) →
    ∀ (O : Finset Site) (n : ℕ),
      ∃ W, Reserve μ r O n (Real.exp (2 * bad.card) * C) W

theorem exceptions : ∃ ε C : ℝ, Exceptions ε C := by
  obtain ⟨ε,C,hε,hC,h⟩ := Animal.majorant_except (half_pos decay_pos)
  refine ⟨ε,C,hε,hC,?_⟩
  intro Ω _ μ _ r bad h₁ h₂ h₃ O n
  choose F hm hp hb hi hroot using fun o : ↥O => h μ r bad h₁ h₂ h₃ o n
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
      (by rw [Finset.card_univ,Fintype.card_coe,nsmul_eq_mul, mul_assoc (Real.exp _)])
  · intro o ho S hS hr x
    exact (hroot ⟨o,ho⟩ S hS hr x).trans (Finset.single_le_sum
      (f := fun j => F j x) (fun j _ => zero_le_one.trans (hp j x))
      (Finset.mem_univ _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Probe
end
