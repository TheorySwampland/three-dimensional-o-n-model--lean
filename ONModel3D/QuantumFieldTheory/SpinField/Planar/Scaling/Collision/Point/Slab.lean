module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Point.Isolate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Point.Slab.Geometry

/-! Split the left group first. Every admissible split leaves the right
group isolated, with the remaining labels distinct, so its reading is
already determined by the one-group estimate. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud

open QFTInfra.Foundation
open Collision.Ring (Wall)
open List (replicate)

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ : ℝ}
    {b : ℕ → ℝ}

theorem resolved_one (h : Input ν S z μ Δ) (hg : GridLimit ν z (powerKernel Δ))
    (hu : UnitCovariance μ Δ) (hb : CollisionLaw μ Δ b) {w : Wall} {x : Point 2}
    {U V : List (Point 2)} (hi : Isolated w x U V) (hn : (U ++ V).Nodup) (k : ℕ) :
    Resolved ν z (replicate k x ++ U) V := by
  refine resolve_group h hg hu hb hi hn.disjoint k (neg_pos.mpr hi.1) fun P hp hc => ?_
  exact resolved_of_nodup h hg ((hc.interior le_rfl).append_nodup hi.2 hp hn)

theorem resolved_slab (h : Input ν S z μ Δ) (hg : GridLimit ν z (powerKernel Δ))
    (hu : UnitCovariance μ Δ) (hb : CollisionLaw μ Δ b) {x y : Point 2}
    {X Y : List (Point 2)} (hxy : x 0 < y 0) (hs : ∀ u ∈ X ++ Y, x 0 < u 0 ∧ u 0 < y 0)
    (hn : (X ++ Y).Nodup) (k l : ℕ) :
    Resolved ν z (replicate k x ++ X) (replicate l y ++ Y) := by
  obtain ⟨a, b, ha, hd, θ, ht, hw⟩ := slab_walls hxy hs hn k l
  refine resolve_group h hg hu hb ha hd k ht fun P hp hc => ?_
  obtain ⟨hi, he⟩ := hw P hp hc
  exact (resolved_one h hg hu hb hi he l).comm h hg (hi.replicate_disjoint he.disjoint l)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud
