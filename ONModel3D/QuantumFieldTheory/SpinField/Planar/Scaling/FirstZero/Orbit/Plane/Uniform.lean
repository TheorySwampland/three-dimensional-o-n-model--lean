module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.General
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Plane.Definition

/-! The two interior lists may overlap because one list is reflected.
The common value is the reading at the distance to the reflected
point, taken on the same sample. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit

open Collision QFTInfra.Foundation
open Collision.Ring (Wall)
open Cloud (Close ne_mirror_of_neg)
open Return (Tail)

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Γ : Ring.Gauge} {Δ : ℝ}
    {U : Tail} {X Y : List (Point 2)}

theorem reflected_close_at (h : SampleAt ν S z μ Γ U)
    (k : ℕ) {w : Wall} {x : Point 2} (hx : w.gap x < 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ P Q : List (Point 2), P.Nodup → Q.Nodup →
      Close δ P (List.replicate k x) → Close δ Q (List.replicate k x) →
      |reflected U ν z w P Q - reading μ k x (w.mirror x)| ≤ ε := by
  obtain ⟨ρ,hρ,he⟩ := readout_collision_on h.toSnapshot k (ne_mirror_of_neg hx) ε hε
  refine ⟨min ρ (-w.gap x), lt_min hρ (neg_pos.mpr hx), ?_⟩
  intro P Q hi hj hp hq
  have hd : min ρ (-w.gap x) ≤ -w.gap x := min_le_right _ _
  have hn := (hp.interior hd).mirror_nodup (hq.interior hd) hi hj
  refine he Q (P.map w.mirror) hn (hq.mono (min_le_left _ _)) ?_
  simpa only [List.map_replicate] using (hp.mono (min_le_left _ _)).mirror w

theorem list_comm_at (h : SampleAt ν S z μ Γ U) (hi : (X ++ Y).Nodup) :
    list U ν z X Y = list U ν z Y X := by
  rw [← joint_of_nodup_on h.toSnapshot hi, ← joint_of_nodup_on h.toSnapshot (List.perm_append_comm.nodup_iff.mp hi)]
  exact joint_comm_on U h.toSeparatedBound hi.disjoint

theorem Resolved.comm_at (hres : Resolved U ν z X Y) (h : SampleAt ν S z μ Γ U)
    (hd : X.Disjoint Y) : Resolved U ν z Y X := by
  rw [Resolved, ← joint_comm_on U h.toSeparatedBound hd]
  intro ε hε
  obtain ⟨δ,hδ,he⟩ := hres ε hε
  refine ⟨δ,hδ,fun P N hi hp hn => ?_⟩
  rw [list_comm_at h hi]
  exact he N P (List.perm_append_comm.nodup_iff.mp hi) hn hp

theorem resolved_of_nodup_at (h : SampleAt ν S z μ Γ U)
    (hn : (X ++ Y).Nodup) : Resolved U ν z X Y := by
  rw [Resolved, joint_of_nodup_on h.toSnapshot hn]
  exact readout_of_nodup_on h.toSnapshot hn

theorem reflected_close (h : Sample ν S z μ Δ U)
    (k : ℕ) {w : Wall} {x : Point 2} (hx : w.gap x < 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ P Q : List (Point 2), P.Nodup → Q.Nodup →
      Close δ P (List.replicate k x) → Close δ Q (List.replicate k x) →
      |reflected U ν z w P Q - reading μ k x (w.mirror x)| ≤ ε :=
  reflected_close_at h.general k hx hε

theorem list_comm (h : Sample ν S z μ Δ U) (hi : (X ++ Y).Nodup) :
    list U ν z X Y = list U ν z Y X :=
  list_comm_at h.general hi

theorem Resolved.comm (hres : Resolved U ν z X Y) (h : Sample ν S z μ Δ U)
    (hd : X.Disjoint Y) : Resolved U ν z Y X :=
  Resolved.comm_at hres h.general hd

theorem resolved_of_nodup (h : Sample ν S z μ Δ U)
    (hn : (X ++ Y).Nodup) : Resolved U ν z X Y :=
  resolved_of_nodup_at h.general hn

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit
