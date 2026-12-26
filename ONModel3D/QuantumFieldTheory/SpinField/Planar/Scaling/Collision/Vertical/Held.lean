module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Vertical.Held.Word
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Vertical.Pick
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Lower.Mean

/-! A fixed positive wall eventually lies beyond every central or
selected site. At a finite collection of radii, the same side contains
the support of the entire mixture. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Vertical

open Filter
open Cloud (Stage cluster cluster_le mesh_limit spot)
open Lower (wall zone mix spread)
open NonGaussian.Harmonic.Spatial (unit_zero)

variable {c : ℝ}

theorem held_spot (hc : 0 < c) :
    ∀ᶠ a in (cluster : Filter Stage), ((spot 0 a).support : Set Site) ⊆ plane c a := by
  have h₀ : ∀ x ∈ [0], (wall c).gap x < 0 :=
    List.forall_mem_singleton.mpr (sub_neg.mpr hc)
  filter_upwards [((Cloud.packet_points [0]).mono cluster_le).other cluster_le h₀] with a ha
  exact ha (spot 0 a) List.mem_cons_self

theorem held_site (Δ : ℝ) (hc : 0 < c) :
    ∀ᶠ p in sample Δ, p.2 ∈ plane c p.1.2 := by
  have hu := unit_zero ((mesh_limit.mono_left cluster_le).comp (sample_stage Δ))
  have hg := (((wall c).gap_continuous.tendsto 0).comp
    ((sample_point Δ).mono_right nhdsWithin_le_nhds)).neg
  have ht : 0 < -(wall c).gap 0 := neg_pos.mpr (sub_neg.mpr hc)
  filter_upwards [hu.eventually_lt hg ht] with p hp
  exact (wall c).mem_other hp.le

theorem held_mix (Δ : ℝ) (hc : 0 < c) :
    ∀ᶠ p in spread, ((mix Δ p.1 p.2).support : Set Site) ⊆ plane c p.2 := by
  have hs := Lower.spread_all (P := fun r a => ∀ i ∈ (zone Δ r).sites a.2, i ∈ plane c a)
    (sample_iff.mp (held_site Δ hc))
  filter_upwards [hs] with p hp i hi
  obtain ⟨r,hr,hi⟩ := Lower.mix_mem hi
  exact hp r hr i (Lower.window_mem hi)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Vertical
