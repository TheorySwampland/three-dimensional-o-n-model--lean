module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Scale.Cover

/-! # Uniform prediction and mixed-word cancellation above the cubic threshold -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Charge

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction Construction.ContactGrid
open Construction.Response (mesh mesh_val mesh_vanishing)
open scoped Topology ContDiff

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {Q : Tests} {c : Part}
    {n : ℕ → ℕ} {p u : ℝ} {Z : Local c n}

/-- Uniformity includes all larger radii at once, with no upper bound
on their ratio to the inverse mesh. -/
theorem uniform_prediction (hc : PredictionComparison IsBoundedObservable)
    (h : ClosedAt ν Q c p) (hn : Tendsto n atTop atTop)
    (hd : Z.source.Degree p) (hi : Z.Invisible ν Q)
    (hu : 0 < u) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ k : ℕ, ⌊u * n j⌋₊ ≤ k → prediction (Z.X j) k < ε := by
  let r := min u 1
  have hr : 0 < r := lt_min hu one_pos
  obtain ⟨Y,hY⟩ := zoom Z hn hr
  have hs := h _ (fraction_grows hn hr) Y (zoom_degree hn hr hc hd hY)
    (zoom_invisible hn hr (min_le_right ..) hi hY)
  rw [hY] at hs
  obtain ⟨D,hD,hcomp⟩ := hc
  have hl := hs.const_mul D
  rw [mul_zero] at hl
  filter_upwards [hl.eventually_lt_const hε,Z.support_fraction hr,
    (fraction_grows hn hr).eventually hcomp] with j hj hs hc' k hk
  have he : ⌊r * n j⌋₊ ≤ k :=
    (Nat.floor_mono (mul_le_mul_of_nonneg_right (min_le_left ..) (Nat.cast_nonneg _))).trans hk
  exact (hc' _ (Z.bounded j) (dependsOn_box_mono hs (Z.support j)) _ he).trans_lt hj

theorem null_of_closed (hc : PredictionComparison IsBoundedObservable)
    (h : ClosedAt ν Q c p) (hn : Tendsto n atTop atTop)
    (hd : Z.source.Degree p) (hi : Z.Invisible ν Q) : Z.source.Null := by
  intro u hu
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [uniform_prediction hc h hn hd hi hu hε] with j hj
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (prediction_nonneg _ _)]
  exact hj _ le_rfl

theorem common_interval (hc : PredictionComparison IsBoundedObservable)
    (h : ∀ c, ClosedAt ν Q c 3) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ c, ClosedAt ν Q c (3 + δ) := by
  obtain ⟨r,hr,h₁⟩ := (h .diagonal).above (by norm_num) hc
  obtain ⟨s,hs,h₂⟩ := (h .shear).above (by norm_num) hc
  refine ⟨min r s,lt_min hr hs,?_⟩
  rintro (_|_)
  · exact h₁.mono (add_le_add_right (min_le_left _ _) 3)
  exact h₂.mono (add_le_add_right (min_le_right _ _) 3)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Charge
end
