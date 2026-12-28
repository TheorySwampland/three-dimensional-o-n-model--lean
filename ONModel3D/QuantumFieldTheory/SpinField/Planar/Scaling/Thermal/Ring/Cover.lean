module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Cover.Rim
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Cover.Single

/-! The critical two-cut comparison from the two one-wall bounds.
The cost is uniform in the collar, the ratio of the two radii, the
lattice length and the preparation of the charged pair. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Cover

open Filter

variable {C : ℝ}

/-- The constant is chosen before either geometric parameter. The
annular test in the conclusion can vary with the lattice step. -/
theorem double (ht : Current.BoundedTwist) (hC : 0 < C) :
    ∃ U > (0 : ℝ), ∀ {B K n : ℕ} {p : Wall.Pair} {d : ℝ},
      Wall.Geometry p B K n → Cover p B K n d C → DoubleComparison p B K n d U := by
  obtain ⟨D,hD,h⟩ := uniform ht
  exact ⟨C^2 * D,by positivity,fun {_ _ _ _ _} hg hw => hw.comparison hg hC.le (h hg)⟩

/-- A bound on the iterated upper limit of the two wall ratios suffices.
The filter may contain the lattice, preparation and far-point limits
simultaneously. Only a single strict enlargement of C is used. -/
theorem eventual (ht : Current.BoundedTwist) (C : ℝ) :
    ∃ U > (0 : ℝ), ∀ {ι : Type*} (l : Filter ι) (n : ι → ℕ) (p : ι → Wall.Pair)
      (B K : ℕ) (d : ℝ), (∀ᶠ i in l, Wall.Geometry (p i) B K (n i)) →
      (∀ c > C, ∀ᶠ i in l, Cover (p i) B K (n i) d c) →
      ∀ᶠ i in l, DoubleComparison (p i) B K (n i) d U := by
  let c := max C 0 + 1
  have hc : 0 < c := (le_max_right ..).trans_lt (lt_add_one _)
  obtain ⟨U,hU,h⟩ := double ht hc
  refine ⟨U,hU,fun {_} l n p B K d hg hw => ?_⟩
  filter_upwards [hg,hw c ((le_max_left ..).trans_lt (lt_add_one _))] with i hi hi'
  exact h hi hi'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Cover
