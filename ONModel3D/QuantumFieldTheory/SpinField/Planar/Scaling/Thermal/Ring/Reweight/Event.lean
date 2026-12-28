module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Reweight.Comparison

/-! The whole trial, including all four crossing tests, is a local
event in the annulus. The bond experiment can therefore be integrated
out at any prescribed coupling, retaining only an annular spin test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete

open MeasureTheory StatisticalMechanics PhaseDiagram
open Bond (Sample)
open XY.Current (mem_internal)

variable {B K n : ℕ} {p : Wall.Pair} {v : Belt Sample B K}

theorem crossing_local (B K n : ℕ) (k : Colour.Leg) :
    Bond.Local (annulus B K n) {ω | Crossing B K n k ω} := by
  refine ⟨measurable_crossing _ _ _ _, fun ω ξ hx he => ?_⟩
  have hr : Bond.restrict (annulus B K n) ω = Bond.restrict (annulus B K n) ξ := by
    funext i e
    obtain ⟨h₁, h₂⟩ := mem_internal.mp e.property
    exact he _ _ h₁ h₂
  have hl : Bond.labels (annulus B K n) ω = Bond.labels (annulus B K n) ξ := by
    unfold Bond.labels
    rw [hr]
  change Crossing B K n k ω ↔ Crossing B K n k ξ
  unfold Crossing
  rw [hl]
  refine exists_congr fun x => and_congr_right fun h => ?_
  unfold Bond.signed
  rw [hx x h]

theorem success_local (hs : v.spin = Prod.fst) (hg : Wall.Geometry p B K n) (m d : ℝ) :
    Bond.Local (annulus B K n) ((observe p B K n).trial v n m d).success := by
  have h (e : Bool) : Bond.Local (annulus B K n) ((observe p B K n).event v n m e) :=
    (frame_local hs hg _ m e).mono (active_annulus hg e)
  refine ⟨measurable_success hs hg m d, fun ω ξ hx he => ?_⟩
  have hm (k) : ω ∈ miss B K n k ↔ ξ ∈ miss B K n k :=
    (crossing_local B K n (finTwoEquiv.symm k.1, k.2)).compl.agree ω ξ hx he
  have h₀ := ((h false).inter (h true)).agree ω ξ hx he
  change ω ∈ ((observe p B K n).trial v n m d).good \ ⋃ k, miss B K n k ↔
    ξ ∈ ((observe p B K n).trial v n m d).good \ ⋃ k, miss B K n k
  simp only [Set.mem_sdiff, Set.mem_iUnion]
  exact and_congr h₀ (not_congr (exists_congr hm))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete
end
