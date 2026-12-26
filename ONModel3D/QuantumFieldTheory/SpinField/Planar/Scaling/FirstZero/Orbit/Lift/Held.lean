module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Lift.Pick
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Vertical.Held.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Lower.Gauge

/-! A positive wall separates the central packet and every selected
mark from the exterior. The stage is shared by the whole mixture. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Lift

open Collision Filter
open Return (Tail)
open Cloud (Stage mesh_limit spot)
open Lower (wall zoneAt mix mixAt)
open Vertical (plane)
open NonGaussian.Harmonic.Spatial (unit_zero)

variable {c : ℝ}

theorem held_spot (U : Tail) (hc : 0 < c) :
    ∀ᶠ a in (stage U : Filter Stage), ((spot 0 a).support : Set Site) ⊆ plane c a := by
  have h₀ : ∀ x ∈ [0], (wall c).gap x < 0 :=
    List.forall_mem_singleton.mpr (sub_neg.mpr hc)
  filter_upwards [((Cloud.packet_points [0]).other le_rfl h₀).filter_mono (cluster_le U)]
    with a ha
  exact ha (spot 0 a) List.mem_cons_self

theorem held_site (q : Cycle) (Δ : ℝ) (hc : 0 < c) :
    ∀ᶠ p in sample q Δ, p.2 ∈ plane c p.1.2 := by
  have hu := unit_zero ((mesh_limit.mono_left (cluster_le q.main)).comp (sample_stage q Δ))
  have hg := (((wall c).gap_continuous.tendsto 0).comp
    ((sample_point q Δ).mono_right nhdsWithin_le_nhds)).neg
  have ht : 0 < -(wall c).gap 0 := neg_pos.mpr (sub_neg.mpr hc)
  filter_upwards [hu.eventually_lt hg ht] with p hp
  exact (wall c).mem_other hp.le

theorem held_mix_at (q : Cycle) (Γ : Ring.Gauge) (hc : 0 < c) :
    ∀ᶠ p in q.spread, ((mixAt Γ p.1 p.2).support : Set Site) ⊆ plane c p.2 := by
  have hs := q.spread_all (P := fun r a => ∀ i ∈ (zoneAt Γ r).sites a.2, i ∈ plane c a)
    (sample_iff.mp (held_site q 0 hc))
  filter_upwards [hs] with p hp i hi
  obtain ⟨r,hr,hi⟩ := Lower.mix_mem_at hi
  exact hp r hr i (Lower.window_mem hi)

theorem held_mix (q : Cycle) (Δ : ℝ) (hc : 0 < c) :
    ∀ᶠ p in q.spread, ((mix Δ p.1 p.2).support : Set Site) ⊆ plane c p.2 :=
  held_mix_at q (Ring.homogeneous Δ) hc

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Lift
