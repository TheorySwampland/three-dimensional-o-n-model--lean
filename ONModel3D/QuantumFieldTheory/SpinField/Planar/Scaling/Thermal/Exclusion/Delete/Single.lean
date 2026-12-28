module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Single.Test
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Comparison

/-! The missing-sign branches of the lattice two-wall comparison.
One uniform coefficient works at either end, for all four alternatives
and every annular coupling between zero and criticality. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Cover

open Filter
open Bond (Sample)
open Thermal.Ring (radius)
open Single (Ready price price_pos)

variable {C : ℝ}

/-- Fix the constant before the geometric parameters, the lattice
spacing, the sources, and the mass threshold. -/
theorem single (ht : Current.BoundedTwist) (hC : 0 < C) :
    ∃ U > (0 : ℝ), ∀ {B K n : ℕ} {p : Wall.Pair} {m d : ℝ} (v : Belt Sample B K),
      v.spin = Prod.fst → (∀ b, v.law n b = law K (radius B K n) b) →
      Wall.Geometry p B K n → Ready B K n → Cover p B K n d C → SingleCut v p n m d U := by
  obtain ⟨D, _, hD⟩ := ht
  refine ⟨C * price D ^ 3, mul_pos hC (pow_pos (price_pos D) _), ?_⟩
  intro B K n p m d v hs hv hg hr hw b hb k e
  rw [hs, hv]
  exact Single.estimate hg hr hD hw hC.le hb.1 hb.2 _ k e

/-- The lattice, preparation and far-point limits may use the same
filter. Neither the limiting constant nor the cutoff for the lattice
depends on the varying annular temperature. -/
theorem single_eventual (ht : Current.BoundedTwist) (C : ℝ) :
    ∃ U > (0 : ℝ), ∀ {ι : Type*} {B K : ℕ} (v : Belt Sample B K),
      v.spin = Prod.fst → (∀ n b, v.law n b = law K (radius B K n) b) →
      ∀ (l : Filter ι) (n : ι → ℕ) (p : ι → Wall.Pair) (m d : ℝ),
      Tendsto n l atTop → (∀ᶠ i in l, Wall.Geometry (p i) B K (n i)) →
      (∀ c > C, ∀ᶠ i in l, Cover (p i) B K (n i) d c) →
      ∀ᶠ i in l, SingleCut v (p i) (n i) m d U := by
  let c := max C 0 + 1
  have hc : 0 < c := (le_max_right ..).trans_lt (lt_add_one _)
  obtain ⟨U,hu,h⟩ := single ht hc
  refine ⟨U,hu,?_⟩
  intro ι B K v hs hv l n p m d hn hg hw
  filter_upwards [hg, hn.eventually (Single.eventually_ready v.collar v.size),
    hw c ((le_max_left ..).trans_lt (lt_add_one _))] with i hi hr hi'
  exact h v hs (hv _) hi hr hi'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Cover
