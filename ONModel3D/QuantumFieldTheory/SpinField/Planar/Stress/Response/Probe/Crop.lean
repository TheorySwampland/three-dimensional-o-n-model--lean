module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Probe.Center
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Chain.Crop
import UniqueCFT.Analysis.HarmonicProfile

/-! Exact disappearance of the two marked roots from the local chain.
Their reports are still present in the posterior of the large table.
Only the short tuples with a marked vertex have vanished. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Probe

open Critical Scaling Filter MeasureTheory QFTInfra.Foundation
open OrderedPhase.Wick (axisDerivative exists_test_lipschitz_bound)
open StatisticalMechanics.Stiffness.Joint (compact_axisDerivative)
open scoped Topology ContDiff
open Mesh
open Metric


variable {I : Type} [Fintype I] {ν : Grid.Law} {T : Grid.Table I} {u : Test}
    {M : ℝ} {x y o a : Point 2}

theorem tuple_flat (ν : Grid.Law) (Y : I × Fin 2 → ℝ)
    (hM : M ≤ 1) {m : ℕ} {i : Fin m → I} (hi : Grid.Included T M m i)
    (ho : ∃ j, T.pos (i j) = o) (hf : Flux.Flat (Flux.field (velocity u.stream)) o M a) :
    Chain.atTuple T.pos ν T.signal T.velocity Y (motion u) (Flux.boundary u.stream) m i = 0 := by
  obtain ⟨j, rfl⟩ := ho
  have hx (k : Fin m) : ‖(T.pos ∘ i) k - T.pos (i j)‖ ≤ M :=
    (UniqueCFT.norm_le_euclidean_radius _).trans (hi.2.2 k j)
  have hd (k l : Fin m) : Critical.Interaction.radius ((T.pos ∘ i) k - (T.pos ∘ i) l) ≤ 1 :=
    (hi.2.2 k l).trans hM
  have hp := (norm_nonneg _).trans (hx j)
  exact Finset.sum_eq_zero fun b _ => mul_eq_zero_of_left (hf.all_zero hp hx hd b).1 _

theorem rooted_flat (ν : Grid.Law) (Y : I × Fin 2 → ℝ) (hM : M ≤ 1)
    (hf : Flux.Flat (Flux.field (velocity u.stream)) (T.pos T.root) M a) (m : ℕ) :
    Chain.rooted T ν Y M (motion u) (Flux.boundary u.stream) m = 0 := by
  unfold Chain.rooted
  apply mul_eq_zero_of_right
  refine Finset.sum_eq_zero fun i _ => ?_
  split
  next hi =>
    exact tuple_flat ν Y hM hi
      ⟨⟨0,hi.1.choose⟩, congrArg T.pos hi.1.choose_spec⟩ hf
  next => rfl

theorem flat_left (d : Cell.Buffer u) (hM : M ≤ d.radius) (hx : x ∈ tsupport ⇑u.left) :
    Flux.Flat (Flux.field (velocity u.stream)) x M (Pi.single 0 u.speed) := by
  intro p hp
  have hm : p ∈ cthickening d.radius (tsupport ⇑u.left) :=
    mem_cthickening_of_dist_le p x _ _ hx
    (by rw [dist_eq_norm]; exact hp.trans hM)
  exact (d.inner p hm).mono fun _ he => funext he

theorem flat_right (d : Cell.Buffer u) (hM : M ≤ d.radius) (hy : y ∈ tsupport ⇑u.right) :
    Flux.Flat (Flux.field (velocity u.stream)) y M 0 := by
  intro p hp
  have hm : p ∈ cthickening d.radius (tsupport ⇑u.right) :=
    mem_cthickening_of_dist_le p y _ _ hy
    (by rw [dist_eq_norm]; exact hp.trans hM)
  exact (d.outer p hm).mono fun _ he => funext he

theorem rooted_mark (ν : Grid.Law) (T : Grid.Table I)
    (z : Spacing → Spacing) (b : Spacing) (h c : ℝ)
    (d : Cell.Buffer u) (hM : M ≤ 1) (hd : M ≤ d.radius)
    (hx : x ∈ tsupport ⇑u.left) (hy : y ∈ tsupport ⇑u.right)
    (Y : (I ⊕ Fin 2) × Fin 2 → ℝ) (j : Fin 2) (m : ℕ) :
    Chain.rooted {extend T z b h c x y with root := .inr j} ν Y M
      (motion u) (Flux.boundary u.stream) m = 0 := by
  fin_cases j
  · exact rooted_flat ν Y hM (flat_left d hd hx) m
  · exact rooted_flat ν Y hM (flat_right d hd hy) m

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Probe
end
