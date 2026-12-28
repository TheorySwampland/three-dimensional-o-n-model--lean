module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Plane.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Joint
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Point.Isolate.Continuity

/-! Nearby separated lists inherit the same joint reading. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return

open Collision Filter QFTInfra.Foundation
open Cloud (Close close_gap)
open FirstZero.Return (Tail)
open scoped Topology

variable {ν : Path} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Γ : Ring.Gauge}
    {U : Tail} {X Y : List (Point 2)}

theorem Resolved.neighborhood_at (hr : Resolved U ν z X Y) (h : SampleAt ν S z μ Γ U)
    (hd : X.Disjoint Y) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ A B, Close δ A X → Close δ B Y →
      |joint U ν z A B - joint U ν z X Y| ≤ ε := by
  obtain ⟨ρ,hρ,hgap⟩ := close_gap hd
  obtain ⟨r,hr',he⟩ := hr ε hε
  refine ⟨min ρ (r / 2), lt_min hρ (half_pos hr'), fun A B ha hb => ?_⟩
  have hab : A.Disjoint B := by
    intro x hx hy
    have hx' := hgap A B (ha.mono (min_le_left _ _)) (hb.mono (min_le_left _ _)) x hx x hy
    exact hρ.not_ge (hx'.trans_eq (dist_self _))
  have hnear : Estimate U ν z A B (joint U ν z X Y) ε := by
    refine ⟨r / 2, half_pos hr', fun P N hi hp hn => he P N hi ?_ ?_⟩
    · exact (hp.trans (ha.mono (min_le_right _ _))).mono (add_halves r).le
    · exact (hn.trans (hb.mono (min_le_right _ _))).mono (add_halves r).le
  exact hnear.joint_le_on h.toSnapshot hab hε.le

theorem Resolved.tendsto_joint_at (hr : Resolved U ν z X Y) (h : SampleAt ν S z μ Γ U)
    (hd : X.Disjoint Y)
    {ι : Type*} {L : Filter ι} {A B : ι → List (Point 2)}
    (ha : ∀ δ : ℝ, 0 < δ → ∀ᶠ i in L, Close δ (A i) X)
    (hb : ∀ δ : ℝ, 0 < δ → ∀ᶠ i in L, Close δ (B i) Y) :
    Tendsto (fun i => joint U ν z (A i) (B i)) L (𝓝 (joint U ν z X Y)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨δ,hδ,he⟩ := hr.neighborhood_at h hd (half_pos hε)
  filter_upwards [ha δ hδ, hb δ hδ] with i hi hj
  rw [Real.dist_eq]
  exact (he _ _ hi hj).trans_lt (half_lt_self hε)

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

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return
