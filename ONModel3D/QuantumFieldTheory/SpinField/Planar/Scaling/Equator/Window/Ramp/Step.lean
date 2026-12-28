module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Gap
import Mathlib.Tactic.Linarith

/-! The gain of the true-spin plan and the crosstalk of the two
auxiliary readings are charged separately. The comparison uses only
the entropy table and the relative positions of the sites. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp

open MeasureTheory StatisticalMechanics UniqueCFT.Entropy Finset
open Stress.Fixed.Construction.Displacement.Report

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {c : Site} {r : ℕ} {J : Finset Site}

namespace Gap

variable (g : Gap c r J) (T : Table ν)

def fee (Y : Panel) := cmi T.H (truth g.P) (truth J) Y.read

def error (Y : Panel) := cmi T.H (truth g.P) (truth J ∪ Y.read) (truth g.Q)

def gain (Y : Panel) (A : Finset Site) :=
  cmi T.H (truth g.P) (truth J ∪ Y.read) (truth A)

def cross (_g : Gap c r J) (T : Table ν) (L R Y : Panel) (A : Finset Site) :=
  cmi T.H L.read (truth J ∪ (Y.read ∪ truth A)) R.read

theorem raw_bound (Y : Panel) : Layer.cmi ν J g.P g.Q ≤ g.fee T Y + g.error T Y := by
  rw [← T.exact_cost]
  exact reveal T.ssa (truth_read g.P Y) _ _

/-- The white panel reads only U. Its price is bounded by a
true-spin comparison for all of U, before the reading is made. -/
theorem fee_le {U : Finset Site} {Y : Panel}
    (hu : U ⊆ g.middle) (hy : Y.support ⊆ U) :
    g.fee T Y ≤ Layer.cmi ν J g.P U := by
  rw [← T.exact_cost, fee]
  have h := reveal T.ssa (truth_disjoint (g.middle_inner.mono_right hu)) Y.read (truth J)
  have hz : cmi T.H (truth g.P) (truth J ∪ truth U) Y.read = 0 := by
    apply T.private_channels
    rw [sites_read]
    exact fun i hi => mem_union_right _ ((mem_truth _ _).mpr (hy hi))
  rwa [hz, add_zero] at h

private theorem generate {B : Finset Site} {X D : Finset Label} (Y : Panel)
    (h : sites D ⊆ J ∪ B) : cmi T.H X (truth J ∪ Y.read ∪ truth B) D = 0 := by
  apply T.private_channels
  intro i hi
  rcases mem_union.mp (h hi) with hj|hb
  · exact mem_union_left _ (mem_union_left _ ((mem_truth _ _).mpr hj))
  · exact mem_union_right _ ((mem_truth _ _).mpr hb)

/-- Releasing the plan costs its own information. In the residual,
one child uses the outer test and the other uses the first panel. -/
theorem splice {L R Y : Panel} {A : Finset Site}
    (hl : L.support ⊆ g.left.band) (hr : R.support ⊆ g.right.band)
    (hy : Y.support ⊆ g.middle) (ha : A ⊆ g.middle) :
    g.error T Y ≤ g.left.error T L + g.right.error T R +
      (g.gain T Y A + g.cross T L R Y A) := by
  have hp := g.middle_inner.mono_right ha
  have hq := g.middle_outer.mono_right ha
  have hm : cmi T.H (truth g.P) (truth J ∪ L.read ∪ truth g.left.Q)
      (Y.read ∪ truth A ∪ truth g.Q) = 0 := by
    apply generate T L
    rw [sites_union, sites_union, sites_read, sites_truth, sites_truth]
    exact (union_subset_union (union_subset hy ha) (Subset.refl _)).trans g.far
  have hn : cmi T.H (truth g.Q) (truth J ∪ R.read ∪ truth g.right.P)
      (Y.read ∪ truth A ∪ L.read) = 0 := by
    apply generate T R
    rw [sites_union, sites_union, sites_read, sites_truth, sites_read]
    exact (union_subset_union (union_subset hy ha) hl).trans g.near
  have es := two_ends T.ssa (truth_disjoint g.left.apart)
    (truth_disjoint g.right.apart.symm)
    (disjoint_union_right.mpr ⟨truth_read _ Y, truth_disjoint hp⟩)
    (disjoint_union_right.mpr ⟨truth_read _ Y, truth_disjoint hq⟩)
    (truth_read g.Q L) (read_disjoint (g.side.mono hl hr)) hm hn
  have ep := reveal T.ssa (truth_disjoint hp) (truth g.Q) (truth J ∪ Y.read)
  rw [union_assoc] at ep
  change g.error T Y ≤ g.gain T Y A + _ at ep
  change cmi T.H (truth g.P) (truth J ∪ (Y.read ∪ truth A)) (truth g.Q) ≤ g.left.error T L + g.right.error T R + g.cross T L R Y A at es
  exact ep.trans (by linarith only [es])

end Gap

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp
end
