module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Relative
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.ScalarLaw
import Mathlib.Topology.Instances.Matrix

/-!
# A canonical continuous wall density at every positive radius

Take the signed quotient directly on the outer layer. Resampling the
strict interior then recovers every bounded reading of the whole cube.
The tensor component and both symmetries hold pointwise.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed

open NonGaussian StatisticalMechanics StatisticalMechanics.PhaseDiagram MeasureTheory
open Construction (freeCube freeCube_interior)
open QFTInfra.Lattice.MaximalCorrelation (signedPermutation)

variable {n : ℕ} {X U : Observable} {L : Observable → Tensor} {c : Part} {δ : ℝ}

namespace SignedWindow

def wall (L : Observable → Tensor) (n : ℕ) : SpinConfiguration 2 → Tensor :=
  relative L (box n \ box (n-1)) (freeCube n)

theorem wall_support (L : Observable → Tensor) (n : ℕ) :
    DependsOn (wall L n) (predictionWall n) := relative_support _ _ _

theorem wall_entry (L : Observable → Tensor) (n : ℕ) (i j : Fin 3) :
    DependsOn (fun σ => wall L n σ i j) (predictionWall n) := relative_entry _ _ _ i j

theorem wall_resamples (hn : 0 < n) :
    ResamplesWindow betaChi (box n \ box (n-1)) (freeCube n) := by
  have hs : box n \ box (n-1) ⊆ box n := Finset.sdiff_subset
  have hh : neighborhood (box n \ box (n-1)) ⊆ neighborhood (box n) :=
    Finset.union_subset_union hs (Finset.union_subset_union
      (Finset.image_mono _ (incident_mono hs)) (Finset.image_mono _ (incident_mono hs)))
  exact fun F => integral_resample_of_interior _ (hh.trans (freeCube_interior hn le_rfl))
    _ _ (observe F)

end SignedWindow

namespace IsCylinderDual

open SignedWindow

theorem continuous_wall (h : IsCylinderDual c U L) (hb : HasCylinderDensityBound L δ) (n : ℕ) :
    Continuous (wall L n) := h.continuous_relative hb _ _

theorem wall_represents (h : IsCylinderDual c U L) (hb : HasCylinderDensityBound L δ)
    (hn : 0 < n) (hX : IsBoundedObservable X) (hx : DependsOn X (box n : Set Site))
    (i j : Fin 3) :
    L X i j = ∫ σ, wall L n σ i j * X σ ∂(freeCube n).toMeasure := by
  have hc : IsCylinderProbe X := ⟨hX, n, hx⟩
  have hd : IsBoundedObservable (fun σ => wall L n σ i j) :=
    .of_continuous ((h.continuous_wall hb n).matrix_elem i j)
  have he := h.relative_represents hb (wall_resamples hn) (hc.gibbsAverage _)
    (gibbsAverage_wall hn hX.1 hx) i j
  rw [h.gibbs hc] at he
  exact he.trans (integral_wall_mul_gibbsAverage hn hd (wall_entry L n i j) hX)

theorem wall_density (h : IsCylinderDual c U L) (hb : HasCylinderDensityBound L δ) (hn : 0 < n) :
    IsWallDensity c L n (wall L n) := by
  refine ⟨?_, wall_support L n, ?_, ?_, fun _ hX hx => h.wall_represents hb hn hX.bounded hx⟩
  · intro i j
    refine scalar_of_freeCube_response ((h.continuous_wall hb n).matrix_elem i j)
      ((wall_entry L n i j).mono (predictionWall_subset n)) ?_
    intro Y hY hy O
    have hcy : IsCylinderProbe Y := ⟨hY, n, hy⟩
    exact (h.wall_represents hb hn (hcy.rotate O).1 (rotate_config_dependsOn hy O) i j).symm.trans
      ((congrArg (fun T : Tensor => T i j) (h.invariant hcy O)).trans
        (h.wall_represents hb hn hY hy i j))
  · intro σ
    obtain ⟨X,hX,he⟩ := h.relative_value (Λ := box n \ box (n-1)) (μ := freeCube n) σ
    rw [wall, he]
    exact h.symmetric hX
  · intro σ
    obtain ⟨X,hX,he⟩ := h.relative_value (Λ := box n \ box (n-1)) (μ := freeCube n) σ
    rw [wall, he]
    exact h.component hX

theorem wall_rotate (h : IsCylinderDual c U L) (hb : HasCylinderDensityBound L δ)
    (hn : 0 < n) (π : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool) (σ : SpinConfiguration 2) :
    wall L n (σ ∘ signedPermutation π (direction ∘ s)) =
      (cubeMatrix π s).transpose * wall L n σ * cubeMatrix π s :=
  (h.wall_density hb hn).continuous_rotate h.restrict (h.continuous_wall hb n) π s σ

end IsCylinderDual

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed
end
