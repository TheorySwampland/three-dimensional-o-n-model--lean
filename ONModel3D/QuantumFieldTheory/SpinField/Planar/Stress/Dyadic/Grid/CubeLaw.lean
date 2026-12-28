module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.Cube

/-! # Cubic reindexing of the public plan -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Grid

open Critical Critical.Interaction NonGaussian MeasureTheory Filter
open StatisticalMechanics.PhaseDiagram
open QFTInfra.Lattice.MaximalCorrelation (signedPermutation)
open scoped Topology

open QFTInfra.Foundation

namespace Cube

theorem offset_measure :
    Root.offsetLaw.toMeasure = (volume.restrict Response.Cell.cube) := by
  have hs : Root.cell ⊆ Response.Cell.cube := by
    intro x hx
    rw [Response.Cell.cube, Metric.mem_closedBall, dist_zero_right,
      pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    intro i
    obtain ⟨h₁,h₂⟩ := Root.mem_cell.mp hx i
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith, h₂.le⟩
  have hu : volume Response.Cell.cube = 1 :=
    (ENNReal.toReal_eq_one_iff _).mp Response.Cell.cube_mass
  exact Measure.restrict_congr_set (ae_eq_of_subset_of_measure_ge hs
    (hu.le.trans Root.volume_cell.ge) Root.measurableSet_cell.nullMeasurableSet
    Response.Cell.compact_cube.measure_lt_top.ne)

variable (π : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool)

theorem offset_preserving :
    MeasurePreserving (point π s) Root.offsetLaw.toMeasure Root.offsetLaw.toMeasure := by
  rw [offset_measure]
  exact point_preserving π s

def act (H : Marks) : Net.Public H ≃ᵐ Net.Public H :=
  (point π s).prodCongr ((MeasurableEquiv.mulLeft (frame π s)).prodCongr (.refl _))

theorem preserving (H : Marks) :
    MeasurePreserving (act π s H) (Net.law H).toMeasure (Net.law H).toMeasure :=
  (offset_preserving π s).prod ((measurePreserving_mul_left (uniformGroup 3).toMeasure
    (frame π s)).prod (MeasurePreserving.id H.law.toMeasure))

theorem offset_ae (H : Marks) :
    ∀ᵐ ω ∂(Net.law H).toMeasure, Root.offset (act π s H ω).1 =
      turn (frame π s) (Root.offset ω.1) := by
  have hp : MeasurePreserving (fun ω : Net.Public H => ω.1)
      (Net.law H).toMeasure Root.offsetLaw.toMeasure := measurePreserving_fst
  have he : ∀ᵐ ω ∂(Net.law H).toMeasure, ω.1 ∈ Root.cell :=
    hp.quasiMeasurePreserving.ae (ae_restrict_mem Root.measurableSet_cell)
  filter_upwards [he, (preserving π s H).quasiMeasurePreserving.ae he] with ω hω hq
  rw [Root.offset, Set.indicator_of_mem hq, Root.offset, Set.indicator_of_mem hω]
  rfl

theorem center_act (H : Marks) (ω : Net.Public H)
    (he : Root.offset (act π s H ω).1 = turn (frame π s) (Root.offset ω.1))
    (k : ℕ) (ℓ : ℝ) (i : Site) :
    Net.center k ℓ (act π s H ω).1 (act π s H ω).2.1 i =
      turn (frame π s) (Net.center k ℓ ω.1 ω.2.1 i) := by
  rw [Net.center, Net.center, he, turn_add, turn_smul]
  rfl

theorem pos_act (W : Window) (ν : Law) (H : Marks) (k : ℕ) (ℓ M : ℝ)
    (ω : Net.Public H) (i : Net.Index k M) :
    (Net.table W ν H k ℓ M (act π s H ω)).pos i =
      turn (frame π s) ((Net.table W ν H k ℓ M ω).pos i) := rfl

end Cube

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Grid
end
