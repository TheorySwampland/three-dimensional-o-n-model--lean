module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.General
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Plane.Definition
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Point.Isolate.Continuity

/-! The readout estimate controls all nearby joint readings on the
same sample, including centers that repeat within a single sign. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit

open Collision Filter QFTInfra.Foundation
open Cloud (Close close_gap)
open Return (Tail)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Γ : Ring.Gauge} {Δ : ℝ}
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

theorem Resolved.neighborhood (hr : Resolved U ν z X Y) (h : Sample ν S z μ Δ U)
    (hd : X.Disjoint Y) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ A B, Close δ A X → Close δ B Y →
      |joint U ν z A B - joint U ν z X Y| ≤ ε :=
  Resolved.neighborhood_at hr h.general hd hε

theorem Resolved.tendsto_joint (hr : Resolved U ν z X Y) (h : Sample ν S z μ Δ U)
    (hd : X.Disjoint Y)
    {ι : Type*} {L : Filter ι} {A B : ι → List (Point 2)}
    (ha : ∀ δ : ℝ, 0 < δ → ∀ᶠ i in L, Close δ (A i) X)
    (hb : ∀ δ : ℝ, 0 < δ → ∀ᶠ i in L, Close δ (B i) Y) :
    Tendsto (fun i => joint U ν z (A i) (B i)) L (𝓝 (joint U ν z X Y)) :=
  Resolved.tendsto_joint_at hr h.general hd ha hb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit
