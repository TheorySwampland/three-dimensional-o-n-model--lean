module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Transit.Hit
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Relative.Finite.Flow
import Mathlib.Tactic.Positivity

/-! Convert a local hit to actual time on the very same depleted
graph. All marks are in the intact part of the graph. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Transit

open Filter MeasureTheory StatisticalMechanics
open NonGaussian (betaChi)
open NonGaussian.Threshold (betaChi_pos)
open NonGaussian.Bridge (freeGraph pairResponse)
open NonGaussian.Bridge.Occupation (time time_bound time_measurable)
open NonGaussian.Relative (clock)
open Thermal.Ring.Patch (inclusion)
open Record.Contact (around)
open Thermal.Length

variable {Λ S : Finset Site} {q : ↥Λ → ℝ}
    {ν : ProbabilityMeasure (SpinConfiguration 2)}

local notation "G" => freeGraph betaChi_pos.le Λ

theorem spent_eq (hq : 0 ≤ q) (hu : q ≤ 1) (a b : ↥Λ) (h : S ⊆ Λ)
    (hf : ∀ x : ↥Λ, x.val ∈ S → q x = 1) (f : Site → ↥Λ)
    (he : ∀ z ∈ S, (f z).val = z) :
    (∫ t, (clock f).spent S t ∂NonGaussian.Bridge.Marked.law G q a b) =
      ∑ j : ↥S, pairResponse G q a b (inclusion h j) / 2 := by
  have := NonGaussian.Bridge.Marked.law_finite G a b hq
  have hi (x : Site) (_ : x ∈ S) :
      Integrable (time (f x)) (NonGaussian.Bridge.Marked.law G q a b) := by
    refine Integrable.of_bound (time_measurable _).aestronglyMeasurable 1
      (.of_forall fun t => ?_)
    rw [Real.norm_of_nonneg (NonGaussian.Bridge.Occupation.time_bound _ t).1]
    exact (NonGaussian.Bridge.Occupation.time_bound _ t).2
  simp only [NonGaussian.Relative.Clock.spent,clock]
  rw [integral_finsetSum _ hi,← Finset.sum_attach S,Finset.univ_eq_attach]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show f j.val = inclusion h j from Subtype.ext (he j.val j.property)]
  exact NonGaussian.Bridge.Marked.integral_time G hq hu a b _ (hf _ j.property)

theorem time_hit (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist) :
    ∃ K : ℝ, 0 < K ∧ ∀ (i : ℕ) {Λ : Finset Site} (q : ↥Λ → ℝ) (z : Site),
      0 ≤ q → q ≤ 1 → (∀ x : ↥Λ, x.val ∈ around z (10*2^i) → q x = 1) →
      ∀ f : Site → ↥Λ, (∀ x ∈ around z (10*2^i), (f x).val = x) →
      ∀ a b : ↥Λ, a.val ∉ around z (10*2^i) → b.val ∉ around z (10*2^i) →
      (Arrival.visit (freeGraph betaChi_pos.le Λ) q a b
        (fun x => x.val ∈ around z (2^i))).toReal * Mesh.unit ν (2^i) ≤
        K * ∫ t, (clock f).spent (around z (10*2^i)) t
          ∂NonGaussian.Bridge.Marked.law (freeGraph betaChi_pos.le Λ) q a b := by
  obtain ⟨K,hK,h⟩ := hit hν ht
  refine ⟨K,hK,?_⟩
  intro i Λ q z hq hu hf f he a b ha hb
  have hs : around z (10*2^i) ⊆ Λ := fun x hx => he x hx ▸ (f x).property
  rw [spent_eq hq hu a b hs hf f he]
  exact h i q z hq hu hs hf a b ha hb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Transit
