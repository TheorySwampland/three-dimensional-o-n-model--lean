module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Plane.Group
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Plane.Perm
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Plane.Continuity

/-! Split the first endpoint inside its separating plane. For each
such split the other endpoint remains isolated. Both readouts use the
same chosen sample, including the repeated endpoint labels. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit

open Collision QFTInfra.Foundation
open Collision.Ring (Wall)
open Cloud (Isolated slab_walls)
open List (replicate)
open Return (Tail)

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2}
    {Γ : Ring.Gauge} {Δ : ℝ} {U : Tail}

theorem resolved_one_at (h : SampleAt ν S z μ Γ U) {w : Wall} {x : Point 2}
    {X Y : List (Point 2)} (hi : Isolated w x X Y) (hn : (X ++ Y).Nodup) (k : ℕ) :
    Resolved U ν z (replicate k x ++ X) Y := by
  refine resolve_group_at h hi hn.disjoint k (neg_pos.mpr hi.1) fun P hp hc => ?_
  exact resolved_of_nodup_at h ((hc.interior le_rfl).append_nodup hi.2 hp hn)

theorem resolved_slab_at (h : SampleAt ν S z μ Γ U) {x y : Point 2}
    {X Y : List (Point 2)} (hxy : x 0 < y 0) (hs : ∀ u ∈ X ++ Y, x 0 < u 0 ∧ u 0 < y 0)
    (hn : (X ++ Y).Nodup) (k l : ℕ) :
    Resolved U ν z (replicate k x ++ X) (replicate l y ++ Y) := by
  obtain ⟨a, b, ha, hd, θ, ht, hw⟩ := slab_walls hxy hs hn k l
  refine resolve_group_at h ha hd k ht fun P hp hc => ?_
  obtain ⟨hi, he⟩ := hw P hp hc
  exact (resolved_one_at h hi he l).comm_at h (hi.replicate_disjoint he.disjoint l)

theorem resolved_one (h : Sample ν S z μ Δ U) {w : Wall} {x : Point 2}
    {X Y : List (Point 2)} (hi : Isolated w x X Y) (hn : (X ++ Y).Nodup) (k : ℕ) :
    Resolved U ν z (replicate k x ++ X) Y :=
  resolved_one_at h.general hi hn k

theorem resolved_slab (h : Sample ν S z μ Δ U) {x y : Point 2}
    {X Y : List (Point 2)} (hxy : x 0 < y 0) (hs : ∀ u ∈ X ++ Y, x 0 < u 0 ∧ u 0 < y 0)
    (hn : (X ++ Y).Nodup) (k l : ℕ) :
    Resolved U ν z (replicate k x ++ X) (replicate l y ++ Y) :=
  resolved_slab_at h.general hxy hs hn k l

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit
