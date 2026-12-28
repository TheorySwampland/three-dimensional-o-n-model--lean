module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Pair.Square

/-! The close-pair cost of the actual two-strand overlaps. This is
a finite graph observable at the physical field, with the volume
cutoff taken at fixed field and radius. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Pair

open Filter NonGaussian Threshold Qualification
open IntegerCharge.Growth.History (State)
open StatisticalMechanics.PhaseDiagram.Threshold (Side Cube project)

variable {ν : State} {δ A : ℝ}

theorem local_cost (hν : IsFreeBoundaryState betaChi ν)
    (hδ : 0 < δ) (hA : 1 ≤ A)
    (hy : ∀ j : ℕ, Charge.Regular (Charge.mass ν) δ A (2^j)) :
    ∃ a C : ℝ, 0 < a ∧ 0 < C ∧ ∀ j : ℕ, ∀ h : ℝ, ∀ hh : 0 < h,
      magnet h ≤ a * Real.sqrt (boxDensity ν (2^j)) →
      ∀ᶠ L : Side in atTop,
        (Tape.overlap (rotor L hh.le)).close (project L) (2^j) ≤ Fintype.card (Cube L) *
          (C * ((↑((2:ℕ)^j):ℝ)^3 * amplitude ν (2^j)^4)) := by
  obtain ⟨m,_,_,a,C,ha,hC,hb⟩ := Overlap.local_meeting hν hδ hA hy
  refine ⟨a,C,ha,hC,fun j h hh hm => ?_⟩
  filter_upwards [hb j h hh hm] with L hL
  exact hL _ (Tape.dominates _ m)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Pair
