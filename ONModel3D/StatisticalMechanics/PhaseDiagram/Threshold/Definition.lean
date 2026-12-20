module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Threshold.Side
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Threshold.Pair
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Threshold.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Periodic

/-! Periodic susceptibility and its onset, continuity/endpoint.md,
lines 5–12. The finite sum ranges over the entire torus with no volume
or component normalization. The box sum of an infinite state is used
only for fixed-window comparisons. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Threshold

open Filter
open scoped Topology

open MeasureTheory
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField
open scoped InnerProductSpace

variable {N : ℕ+} {β : ℝ} {μ ν : ProbabilityMeasure (SpinConfiguration N)}

def chi (N : ℕ+) (β : ℝ) (L : Side) : ℝ := whole N β (project L)

def unbounded (N : ℕ+) : Set ℝ :=
  {β | 0 < β ∧ ¬ BddAbove (Set.range (chi N β))}

def betaStar (N : ℕ+) : ℝ := sInf (unbounded N)

theorem chi_eq (N : ℕ+) (β : ℝ) (L : Side) :
    chi N β L = ∑ y : Cube L, ∫ η, ⟪(η 0).val,(η y).val⟫_ℝ
      ∂(torusLaw N β (project L)).toMeasure := rfl

theorem pair_nonneg (N : ℕ+) (hb : 0 ≤ β) (L : Side) (y : Cube L) :
    0 ≤ pair N β (project L) 0 y := by
  obtain ⟨x,rfl⟩ := project_surjective L y
  rw [← pair_eq]
  exact (Critical.positive_torus N hb _).twoPoint_nonneg _

theorem local_le (N : ℕ+) (hb : 0 ≤ β) (L : Side) {r : ℕ}
    (hi : Set.InjOn (project L) (box r : Set Site)) :
    Critical.susceptibility (torusState N β (project L)) r ≤ chi N β L := by
  classical
  rw [Critical.susceptibility]
  simp only [pair_eq]
  rw [← Finset.sum_image (f := pair N β (project L) 0) hi]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    (fun x _ _ => pair_nonneg N hb L x)

theorem sequence_unbounded {ι : Type*} {l : Filter ι} [l.NeBot]
    {a : ι → Side} (N : ℕ+) (hb : 0 < β)
    (h : Tendsto (fun i => chi N β (a i)) l atTop) : β ∈ unbounded N := by
  refine ⟨hb,?_⟩
  rintro ⟨R,hR⟩
  obtain ⟨i,hi⟩ := (h.eventually_gt_atTop R).exists
  exact hi.not_ge (hR ⟨a i,rfl⟩)

theorem unbounded_bddBelow (N : ℕ+) : BddBelow (unbounded N) := ⟨0,fun _ h => h.1.le⟩

theorem betaStar_le (h : β ∈ unbounded N) : betaStar N ≤ β :=
  csInf_le (unbounded_bddBelow N) h

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Threshold
end
