module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Probe.Short

/-! Only tuples with a position in the unit thickening of the stream
support can contribute, even when the edges are very long. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Support

open Critical Scaling Filter MeasureTheory QFTInfra.Foundation
open OrderedPhase.Wick (axisDerivative exists_test_lipschitz_bound)
open StatisticalMechanics.Stiffness.Joint (compact_axisDerivative)
open scoped Topology ContDiff
open Mesh Metric


variable {u : Test} {x y : Point 2} {n : ℕ}

def active (u : Test) : Set (Point 2) := cthickening 1 (tsupport ⇑u.stream)

theorem compact_active (u : Test) : IsCompact (active u) :=
  u.compact_stream.isCompact.cthickening

theorem off_jet (hx : x ∉ active u) : Probe.motion u x = 0 := by
  have hs : x ∉ tsupport ⇑u.stream := fun h => hx (self_subset_cthickening _ h)
  have hf : Flux.Flat (Flux.field (velocity u.stream)) x 0 0 := by
    intro p hp
    have he := sub_eq_zero.mp (norm_le_zero_iff.mp hp)
    subst p
    exact (velocity_off hs).mono fun _ he => funext he
  exact hf.jet x (by simp)

theorem off_line (hx : x ∉ active u) (y : Point 2) : Flux.cutLine u.stream x y = 0 := by
  unfold Flux.cutLine
  split
  next h =>
    have hn : ‖y-x‖ ≤ 1 := by
      rw [norm_sub_rev]
      exact (Collision.norm_le_radius _).trans h
    unfold Flux.line
    refine (intervalIntegral.integral_congr (g := fun _ => (0:ℝ)) ?_).trans
      intervalIntegral.integral_zero
    intro t ht
    rw [Set.uIcc_of_le zero_le_one] at ht
    have hd : dist x (x + t • (y-x)) ≤ 1 := by
      rw [dist_comm, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans hn
    exact mul_eq_zero_of_left (image_eq_zero_of_notMem_tsupport
      (fun h => hx (mem_cthickening_of_dist_le _ _ _ _ h hd))) _
  next => rfl

theorem off_coefficient {X : Fin n → Point 2}
    (ho : ∀ i, X i ∉ active u) (d : Fin n → Posterior.Axis) :
    Flux.coefficient u.stream n X d = 0 := by
  have he (i j k : Fin n) : Flux.boundary u.stream (X i) (X j) (X k) =
      Chain.rigidFlux 0 (X i) (X j) (X k) := by
    simp [Flux.boundary, Chain.edgeFlux, off_line (ho j), off_line (ho i),
      Chain.rigidFlux, Chain.velocity]
  exact (Flux.coefficient_congr (x := X) (J := Probe.motion u) (K := fun _ => 0)
    (fun i => off_jet (ho i)) he d).trans (Chain.coefficient_rigid _ _ _ _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Support
end
