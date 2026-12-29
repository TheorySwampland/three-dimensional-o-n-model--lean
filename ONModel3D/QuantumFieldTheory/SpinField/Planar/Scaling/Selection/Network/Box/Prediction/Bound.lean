module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Box.Measurable
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Wall

/-! The finite parent prediction of bounded readings on separated boxes. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Box

open MeasureTheory StatisticalMechanics Stress.Fixed Stress.Fixed.Construction

local notation "Ω" => SpinConfiguration 2
local notation "free" => Recovery.Block.Compact.Cut.law

theorem bounded_product {ι : Type*} (I : Finset ι) {f : ι → Ω → ℝ}
    (hf : ∀ i ∈ I, IsBoundedObservable (f i)) :
    IsBoundedObservable (fun σ => ∏ i ∈ I, f i σ) := by
  classical
  choose C hC using fun i : I => (hf i i.property).2
  refine ⟨Finset.measurable_fun_prod _ (fun i hi => (hf i hi).1),
    ∏ i ∈ I.attach, C i, fun σ => ?_⟩
  rw [Finset.abs_prod, ← Finset.prod_attach]
  exact Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => hC i σ

/-- An absolute parent-wall prediction is bounded by the product of the
individual absolute readings under their own free boxed laws. -/
theorem predicted_product :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {ι : Type*} [DecidableEq ι] (I : Finset ι)
      (o : ι → Site) (r : ι → ℕ) {R : ℕ}, 0 < R →
      (∀ i ∈ I, 1 ≤ r i) →
      (I : Set ι).PairwiseDisjoint (fun i => move (o i) (box (4 * r i))) →
      (∀ i ∈ I, move (o i) (box (4 * r i)) ⊆ box (4 * R)) →
      ∀ f : ι → Ω → ℝ,
        (∀ i ∈ I, IsBoundedObservable (f i)) →
        (∀ i ∈ I, DependsOn (f i) (move (o i) (box (r i)) : Set Site)) →
        prediction (fun σ => ∏ i ∈ I, f i σ) R ≤
          C ^ I.card * ∏ i ∈ I, ∫ σ, |f i σ| ∂(free (move (o i) (box (4 * r i)))).toMeasure := by
  obtain ⟨C, hC, h⟩ := measurable_product
  refine ⟨C, hC, fun {ι} _ I o r {R} hR hr hd hV f hf hs => ?_⟩
  have hb := bounded_product I hf
  refine (prediction_le_integral hR hb.1 (hb.integrable _)).trans ?_
  simp only [Finset.abs_prod]
  exact h I o r hr hd hV (fun i σ => |f i σ|)
    (fun i hi => (hf i hi).1.abs) (fun i _ σ => abs_nonneg _) (fun i hi => (hf i hi).2)
    (fun i hi σ τ he => congrArg abs (hs i hi he))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Box
