module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Compact.Radial

/-! Preserve the actual inner-shell upper bound on the radial orbit.
The weak limit only needs to be tested on exterior cylinders. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Compact

open Filter MeasureTheory QuantumFieldTheory.SpinField
open Critical Critical.Interaction Planar Planar.Scaling Thermal
open Bond (State Observable Magnetic probe)
open Bond.Single (action action_probe resize)
open Uniqueness Uniqueness.Rank.Radial.Wall
open Read (back back_pair space exterior_induction cylinder_probe)
open Read.Word.Variable (Reader innerWall)
open scoped InnerProductSpace Topology

variable {ν : State} {S : LatticeFamily} {f : RealTest} {Q : FieldLaw 2}
    {u : ℕ → ℕ} {p : Ultrafilter ℕ} {X : ℕ → Observable} {Δ : ℝ}
    {s : Spacing} {x : space Q Δ}

theorem reader_le (hS : IsRawField S) (h : Realizes ν S f u Q) (hk : (p : Filter ℕ) ≤ atTop)
    {sc : Scales Q Δ} (hx : Reader ν hS f h.pos p sc s X x) {c : ℝ}
    (hc : ∀ᶠ i in p, ‖innerWall ν s (u i) (X i)‖ ≤ c) : ‖x‖ ≤ c := by
  obtain ⟨w,hw,_,he⟩ := hx
  have hb : ⟪back sc s w,back sc s w⟫_ℝ ≤ c * ‖back sc s w‖ := by
    refine exterior_induction (m := fun z => ⟪back sc s w,z⟫_ℝ ≤ c * ‖z‖)
      (restrict_measurable _ _) (isClosed_le (continuous_const.inner continuous_id)
        (continuous_const.mul continuous_id.norm)) fun F hF => ?_
    rw [back_pair sc s w (cylinder_probe hF Q),← (action sc s).norm_map (probe Q F),action_probe]
    let Y := resize Δ s F
    have hn := ((Bond.strong_read hS f h.pos ν Q Y).norm h.limit.1).mono_left hk
    refine le_of_tendsto_of_tendsto (hw Y) (hn.const_mul c) ?_
    filter_upwards [hc] with i hi
    exact (real_inner_le_norm ..).trans (mul_le_mul_of_nonneg_right hi (norm_nonneg _))
  rw [he]
  rcases eq_or_ne (back sc s w) 0 with h₀ | h₀
  · obtain ⟨i,hi⟩ := hc.exists
    rw [h₀,norm_zero]
    exact (norm_nonneg _).trans hi
  rw [real_inner_self_eq_norm_sq,sq] at hb
  exact le_of_mul_le_mul_right hb (norm_pos_iff.mpr h₀)

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Compact
