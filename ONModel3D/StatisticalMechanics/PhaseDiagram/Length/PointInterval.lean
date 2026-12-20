module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Length.Point

/-! Only the one-site laws need to form a compact set.
Apply the compact optimization lemmas in the topology induced by these laws.
See continuity/marginal.md, line 59, and continuity/sphere.md, lines 17–96. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

open Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace Length

open Set

class CompactMarginals (N : ℕ+) (β : ℝ) : Prop where
  compact : IsCompact (range (pointLaw (N := N) (β := β)))

variable {N : ℕ+} {β : ℝ} {i j : Fin N}

instance ofCompactFamily [CompactSpace (Family N β)] : CompactMarginals N β where
  compact := isCompact_range (show Continuous (pointLaw (N := N) (β := β)) from
    (ProbabilityMeasure.continuous_map (continuous_apply (0 : Site))).comp continuous_subtypeVal)

variable [CompactMarginals N β]

theorem point_le_constrained (i j : Fin N) (F : Polynomial ℝ)
    {b : ℝ} {q : Family N β} (hq : coord j q = b) (x : ℝ) :
    x * coord i q + reading j F q ≤ constrained (coord (β := β) i) (coord j) (reading j F) b x := by
  let : TopologicalSpace (Family N β) := pointTopology N β
  let : CompactSpace (Family N β) := compact_pointTopology CompactMarginals.compact
  exact le_constrained (continuous_pointCoord i) (continuous_pointCoord j)
    (continuous_pointPolynomial j F) hq x

theorem HasMarks.point_concavity (hm : HasMarks β i j) (F : Polynomial ℝ) {b : ℝ}
    (hb : ∃ ν : Family N β, coord j ν = b) :
    ConcaveOn ℝ (Ioi 0) (fun t =>
      constrained (coord (β := β) i) (coord j) (reading j F) b (Real.sqrt t)) := by
  let : TopologicalSpace (Family N β) := pointTopology N β
  let : CompactSpace (Family N β) := compact_pointTopology CompactMarginals.compact
  have hy := continuous_pointCoord (β := β) j
  rw [coord_eq_moment j] at hy hb ⊢
  exact MarkedConcavity.constrained_sqrt hm F (height_continuous j).measurable (height_le j)
    (continuous_pointCoord i) hy (continuous_pointPolynomial j F) hb

theorem HasMarks.point_optimum (hm : HasMarks β i j) (hij : i ≠ j) (F : Polynomial ℝ)
    {b : ℝ} (hb : 0 ≤ b) (hmx : b ≤ spontaneousMagnetization N β) :
    ∃ g : ℝ → ℝ, ContinuousOn g (Ioi 0) ∧ Tendsto g atTop (𝓝 (spontaneousMagnetization N β)) ∧
      ∀ x, 0 < x → ∃ ν : Family N β, coord j ν = b ∧
        x * coord i ν + reading j F ν = constrained (coord (β := β) i) (coord j) (reading j F) b x ∧
        coord i ν = Real.sqrt ((radius ν)^2 - b^2) ∧ radius ν = g x := by
  let : TopologicalSpace (Family N β) := pointTopology N β
  let : CompactSpace (Family N β) := compact_pointTopology CompactMarginals.compact
  obtain ⟨ν,hν,hx,_⟩ := endpoint hij hb hmx
  refine exists_optimum_curve (continuous_pointCoord i) (continuous_pointCoord j)
    (continuous_pointPolynomial j F) hb hmx ⟨ν,hν,hx⟩ ?_ ?_
    (fun ω hω => exists_aligned_reading hij F ω hω) (hm.point_concavity F ⟨ν,hν⟩)
  · intro ω hω
    exact ⟨hω ▸ coord_le_radius j ω,radius_le ω⟩
  · intro ω hω
    rw [← hω]
    exact (le_abs_self _).trans (abs_coord_le_sqrt hij (magnetization ω.val))

theorem HasMarks.point_interval (hm : HasMarks β i j) (hij : i ≠ j) {F : Polynomial ℝ}
    {b A : ℝ} (hb : 0 ≤ b) {q : Family N β} (hq : coord j q = b)
    (hs : A < reading j F q) (he : ∀ ν : Family N β, coord j ν = b →
      radius ν = spontaneousMagnetization N β → reading j F ν = A) :
    ∃ d < spontaneousMagnetization N β, ∀ l ∈ Ico d (spontaneousMagnetization N β),
      ∃ x > 0, ∃ ν : Family N β, coord j ν = b ∧
        x * coord i ν + reading j F ν = constrained (coord (β := β) i) (coord j) (reading j F) b x ∧
        coord i ν = Real.sqrt ((radius ν)^2 - b^2) ∧ radius ν = l :=
  exists_optimum_interval (hm.point_optimum hij F hb
    (hq.symm.le.trans ((coord_le_radius j q).trans (radius_le q)))) (fun ν _ => radius_le ν)
    hq hs he (fun x _ => point_le_constrained i j F hq x)

end Length

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
end
