module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Scan.Read

/-! Telescoping any function of the read set over an initial segment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Scan

open Moderate MeasureTheory
open QuantumFieldTheory.SpinField.Critical.Charge (spinProj)

variable {N : ℕ+} {a b : Fin N} {T : Type} [Fintype T] [DecidableEq T] {R : ℕ}
  (hab : a ≠ b) (H : (Vertex T → Spin N) → ℝ) (P : Plan T R) (ω : Tape T R)
  (σ : Vertex T → Spin N)

theorem collected_empty :
    collected hab H P ω σ ∅ = ∅ := by
  ext v
  simp [mem_collected]

theorem telescope_initial (D : Finset (Slot T R)) (hD : IsLowerSet (D : Set (Slot T R)))
    (Φ : Finset (Vertex T) → ℝ) :
    Φ (collected hab H P ω σ D) - Φ ∅ =
      ∑ i ∈ D, (Φ (post hab H P ω i σ) - Φ (pre hab H P ω i σ)) := by
  induction D using Finset.induction_on_max with
  | empty => simp [collected_empty]
  | insert i D hm ih =>
    have hi : i ∉ D := fun h => (hm i h).false
    have hp : (↑D : Set (Slot T R)) = Set.Iio i := by
      ext j
      refine ⟨hm j, fun hj => ?_⟩
      have hj' : j < i := hj
      exact (Finset.mem_insert.mp (hD hj'.le (Finset.mem_insert_self _ _))).resolve_left hj'.ne
    have hq : (↑(insert i D) : Set (Slot T R)) = Set.Iic i := by
      rw [Finset.coe_insert, hp]
      ext j
      simp [le_iff_eq_or_lt]
    have hr := ih (hp.symm ▸ IsLowerSet.Iio i)
    rw [hq, Finset.sum_insert hi, ← hr, post, pre, read_eq, hp]
    ring

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Scan
end
