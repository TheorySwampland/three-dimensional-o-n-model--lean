module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Point.Isolate.Geometry
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Spot.List.Basic

/-! Simultaneous approximation of two words on one side of a wall.
The two words may overlap because the second center is reflected
before applying the collision law. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud

open QFTInfra.Foundation
open Collision.Ring (Wall)

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ : ℝ}
    {b : ℕ → ℝ} {X Y : List (Point 2)}

theorem reflected_close (h : Input ν S z μ Δ) (hb : CollisionLaw μ Δ b)
    (k : ℕ) {w : Wall} {x : Point 2} (hx : w.gap x < 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ P Q : List (Point 2), P.Nodup → Q.Nodup →
      Close δ P (List.replicate k x) → Close δ Q (List.replicate k x) →
      |reflected ν z w P Q - b k * powerKernel Δ x (w.mirror x)^k| ≤ ε := by
  obtain ⟨ρ,hρ,he⟩ := readout_collision h hb k (ne_mirror_of_neg hx) ε hε
  refine ⟨min ρ (-w.gap x), lt_min hρ (neg_pos.mpr hx), ?_⟩
  intro P Q hi hj hp hq
  have hd : min ρ (-w.gap x) ≤ -w.gap x := min_le_right _ _
  have hn := (hp.interior hd).mirror_nodup (hq.interior hd) hi hj
  refine he Q (P.map w.mirror) hn (hq.mono (min_le_left _ _)) ?_
  simpa only [List.map_replicate] using (hp.mono (min_le_left _ _)).mirror w

theorem Resolved.comm (hres : Resolved ν z X Y) (h : Input ν S z μ Δ)
    (hg : GridLimit ν z (powerKernel Δ)) (hd : X.Disjoint Y) : Resolved ν z Y X := by
  rw [Resolved, ← joint_comm h.toRegular hg hd]
  intro ε hε
  obtain ⟨δ,hδ,he⟩ := hres ε hε
  refine ⟨δ,hδ,fun P N hi hp hn => ?_⟩
  rw [Spot.list_comm h hi]
  exact he N P (List.perm_append_comm.nodup_iff.mp hi) hn hp

theorem resolved_of_nodup (h : Input ν S z μ Δ) (hg : GridLimit ν z (powerKernel Δ))
    (hn : (X ++ Y).Nodup) : Resolved ν z X Y := by
  rw [Resolved, joint_of_nodup h hg hn]
  exact readout_of_nodup h hn

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud
