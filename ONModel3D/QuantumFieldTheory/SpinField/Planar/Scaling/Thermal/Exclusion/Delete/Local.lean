module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Crossing

/-! The local geometry and non-merger hypotheses of the two-cut colour
bound on the actual marked graph. The underlying spin law is arbitrary.
All open-bond queries use the same two-colour sample. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete

open MeasureTheory StatisticalMechanics.PhaseDiagram
open Bond (Sample labels)
open Wall (Geometry)
open Thermal.Ring (inner)

variable {B K n : ℕ} {p : Wall.Pair} {v : Belt Sample B K} {Λ : Finset Site}

theorem measurable_success (hs : v.spin = Prod.fst) (hg : Geometry p B K n) (m d : ℝ) :
    MeasurableSet ((frame p B K n (miss B K n)).trial v n m d).success := by
  have he := frame_local hs hg (miss B K n) m
  exact ((he false).measurable.inter (he true).measurable).diff
    (MeasurableSet.iUnion (measurable_miss B K n))

/-- Completing the sampled annulus to Λ retains both local cluster
partitions as refinements and all four through connections. -/
theorem local_event (hs : v.spin = Prod.fst) (hg : Geometry p B K n)
    (hΛ : annulus B K n ⊆ Λ) (J : LatticeBond → ℝ)
    (μ : ProbabilityMeasure (SpinConfiguration 2)) (m d : ℝ) :
    let a := (frame p B K n (miss B K n)).trial v n m d
    ∀ᵐ ω ∂(Bond.law J μ).toMeasure, Colour.Compatible (labels Λ ω) (v.spin ω) ∧
      ∃ u w : Colour.Local, u.Refines (labels Λ ω) ∧ w.Refines (labels Λ ω) ∧
        (ω ∈ a.endpoint false → u.Good (inner B K) n m (v.spin ω)) ∧
        (ω ∈ a.endpoint true → w.Good 1 n m (v.spin ω)) ∧
        ∀ k : Colour.Leg, ω ∉ a.miss (finTwoEquiv k.1, k.2) → Colour.Through u w (labels Λ ω) k := by
  intro a
  filter_upwards [Bond.ae_sign J μ] with ω hω
  let f := frame p B K n (miss B K n)
  refine ⟨?_, f.record false ω, f.record true ω, ?_, ?_, fun he => he, fun he => he,
    fun _ => through_of_not_miss hg hΛ hω⟩
  · rw [hs]
    exact Bond.compatible Λ hω
  · exact Bond.refines ((active_annulus hg false).trans hΛ) _ _ _
  · exact Bond.refines ((active_annulus hg true).trans hΛ) _ _ _

/-- Once the real-colour comparison for fixed endpoint placements is
known, the whole successful trial pays the eighth power of the mass
threshold on the actual doubly cut graph. -/
theorem colour (hs : v.spin = Prod.fst) (hg : Geometry p B K n)
    {J : LatticeBond → ℝ} {μ : ProbabilityMeasure (SpinConfiguration 2)}
    {m : ℝ} (hm : 0 ≤ m) (d : ℝ)
    (hc : Colour.Bound v.spin (Bond.law J μ) (labels (cutBox B K n)) (inner B K) n) :
    let a := (frame p B K n (miss B K n)).trial v n m d
    m ^ 8 * (Bond.law J μ).toMeasure.real a.success ≤
      pairing v.spin (Bond.law J μ) (inner B K) n / 16 :=
  hc.local_event v.measurable (Ring.inner_pos v.collar v.size)
    (lt_of_lt_of_le (by decide : 0 < 2) hg.fits.outer_steps) hm _
    (measurable_success hs hg m d) (local_event hs hg (annulus_subset hg) J μ m d)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete
end
