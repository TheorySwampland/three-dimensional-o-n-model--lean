module

public import ONModel3D.StatisticalMechanics.Directional.Density
public import ONModel3D.StatisticalMechanics.Directional.Transfer
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! Compare continuous positive one-site densities on the good set
and restore the discarded probabilities, ising-ii/random.md, lines 101–106. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Directional.Density

open MeasureTheory

variable {X : Type} [MeasurableSpace X] [TopologicalSpace X] [BorelSpace X] [CompactSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] (P Q : Density μ)

theorem compare {G : Set X} (hG : MeasurableSet G) {α : ℝ} (ha : α < 1)
    (hp : P.law.toMeasure.real Gᶜ ≤ α) (hq : Q.law.toMeasure.real Gᶜ ≤ α)
    {f : X → ℝ} (hf : Continuous f) {g d : ℝ} (hd : 0 ≤ d)
    (hs : ∀ x ∈ G, ∀ y ∈ G, |f x - f y| ≤ g) (hdif : ∀ x y, |f x - f y| ≤ d) :
    |(∫ x, f x ∂P.law.toMeasure) - ∫ x, f x ∂Q.law.toMeasure| ≤ g + 2*α*d :=
  transfer_le hG ha hp hq (hf.integrable_of_hasCompactSupport (.of_compactSpace _))
    (hf.integrable_of_hasCompactSupport (.of_compactSpace _)) hd hs hdif

theorem compare_tanh {G : Set X} (hG : MeasurableSet G) {α : ℝ} (ha : α < 1)
    (hp : P.law.toMeasure.real Gᶜ ≤ α) (hq : Q.law.toMeasure.real Gᶜ ≤ α)
    {f : X → ℝ} (hf : Continuous f) {g d : ℝ} (hd : 0 ≤ d)
    (hs : ∀ x ∈ G, ∀ y ∈ G, |f x - f y| ≤ g) (hdif : ∀ x y, |f x - f y| ≤ d)
    {c : ℝ} (hg : 0 ≤ g) (hc : 0 ≤ c)
    (ht : ∀ x ∈ G, ∀ y ∈ G, P.val x / Q.val x ≤ Real.exp (4*c) * (P.val y / Q.val y)) :
    |(∫ x, f x ∂P.law.toMeasure) - ∫ x, f x ∂Q.law.toMeasure| ≤ Real.tanh c * g + 2*α*d := by
  have hr : Continuous (fun x => P.val x / Q.val x) :=
    P.continuous.div Q.continuous fun x => (Q.pos x).ne'
  refine transfer_tanh_le hG ha hp hq (hf.integrable_of_hasCompactSupport (.of_compactSpace _))
    (hf.integrable_of_hasCompactSupport (.of_compactSpace _)) hd hs hdif hr.measurable
    hf.measurable (fun x _ => div_pos (P.pos x) (Q.pos x)) ?_ ?_ ?_ ?_ hg hc ht
  · exact hr.integrable_of_hasCompactSupport (.of_compactSpace _)
  · exact (hr.mul hf).integrable_of_hasCompactSupport (.of_compactSpace _)
  · rw [P.mass, Q.restrict]
    simp only [mul_div_cancel₀ _ (Q.pos _).ne']
  · rw [P.restrict, Q.restrict]
    simp only [← mul_assoc, mul_div_cancel₀ _ (Q.pos _).ne']

end QFTModel.ONModel3D.StatisticalMechanics.Directional.Density
