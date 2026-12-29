module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Duality.Estimate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Edge.Exterior.Rectangle

/-! Separation and uniform bounds for genuine full-plane readings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower

namespace Duality

open Set Filter MeasureTheory StatisticalMechanics
open UniqueCFT.Entropy
open Light (Index Patch)
open Light.Plane (rectangle samplePoint step Whole)
open Light.Frequency (displaced displacedSample order)
open NonGaussian (betaChi)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}

open Light
open Light.Plane (rowOn nested nested_le family compact_rectangle)
open Light.Ultra (operators sections)

variable {U : Ultrafilter ℕ} {W : Ultrafilter (ℕ × ℕ)} {t : ℕ → ℝ}
    (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    {a b : ℂ} {δ : ℝ} {Q P : Patch} {X Y : operators Light.Wave.Layer}

include hW in
/-- The exterior can be truncated off a slightly enlarged compact rectangle
without losing a fixed separation. -/
theorem separated (hδ : 0 < δ)
    (hQ : ∀ᶠ p : Index in nested U W, ∀ x ∈ Q p.1 p.2.1, samplePoint t p.1 x ∈ rectangle a b)
    (hP : ∀ᶠ p : Index in nested U W, ∀ y ∈ P p.1 p.2.1, ∀ z ∈ rectangle a b,
      δ ≤ dist (samplePoint t p.1 y) z)
    (hX : Light.Wave.On (nested U W) Q X) (hY : Light.Wave.On (nested U W) P Y) :
    ∀ᶠ i in U, ∃ B C : Finset Sweep.Site, rowOn W X i B ∧ Edge.rowOutside W Y i C ∧
      Inside a b (Real.exp (t i)/2) B ∧
      ∀ E : Finset Sweep.Site, Disjoint E C → Outside a b (δ/2) (Real.exp (t i)/2) E := by
  let D := Metric.cthickening (δ/2) (rectangle a b)
  have hD : IsCompact D := (compact_rectangle a b).cthickening
  have hd : D ⊆ Metric.thickening δ (rectangle a b) :=
    Metric.cthickening_subset_thickening' hδ (half_lt_self hδ) _
  filter_upwards [Edge.rowOn_of_window hW (compact_rectangle a b) hQ hX,
    Edge.rowOutside_of_window hD hd hP hY] with i hi hj
  refine ⟨Edge.region t i a b, Edge.frame t i D hD, hi, hj, ?_, ?_⟩
  · intro x hx
    rw [location_eq]
    exact (Edge.mem_region t i a b x).mp hx
  · intro E hE y hy z hz
    rw [location_eq]
    exact le_of_not_gt fun h =>
      Finset.disjoint_left.mp hE hy ((Edge.mem_frame t i D hD y).mpr
        (Metric.mem_cthickening_of_dist_le _ _ _ _ hz h.le))

/-- Choose a common bound with room for a strict bounded approximation. -/
theorem common_bound (ν : ProbabilityMeasure (SpinConfiguration 2))
    (W : Ultrafilter (ℕ × ℕ)) (X Y : operators Light.Wave.Layer) (L : ℝ) :
    ∃ K : ℝ, 0 < K ∧ L ≤ K ∧ (∀ p, ‖X.val p‖ ≤ K) ∧
      ∀ i, ‖Edge.rowWeak ν W i Y‖ < K := by
  obtain ⟨A, hA⟩ := X.property
  obtain ⟨D, hD⟩ := (Edge.genuine ν W Y).property
  let R := max (max A D) (max L 0)
  have hR : max A D ≤ R := le_max_left _ _
  have hL : max L 0 ≤ R := le_max_right _ _
  exact ⟨R+1, ((le_max_right _ _).trans hL).trans_lt (lt_add_one R),
    ((le_max_left _ _).trans hL).trans (lt_add_one R).le,
    fun p => (hA p).trans (((le_max_left _ _).trans hR).trans (lt_add_one R).le),
    fun i => (hD i).trans_lt (((le_max_right _ _).trans hR).trans_lt (lt_add_one R))⟩

end Duality

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end
