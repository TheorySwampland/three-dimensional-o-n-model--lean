module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Lift.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Layers.Thin.Region
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Vertical.Pick
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Cube

/-! The selected mark belongs to its physical shell at late stages.
The shell radius approaches zero along the prescribed returns, so
the weighted atom is a thin window on the corresponding sample. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Lift

open Collision Filter
open Cloud (Stage atom)
open Lower (zone)
open Vertical (Pick price priceAt weighted weightedAt weighted_mass_at)
open Critical.Interaction (radius)
open NonGaussian.Harmonic.Spatial (point)
open scoped Topology

variable (q : Cycle)

instance (Δ : ℝ) : (sample q Δ).NeBot := by
  refine neBot_iff.mpr fun h => ?_
  obtain ⟨p,hp⟩ := (sample_iff.mp (eventually_false_iff_eq_bot.mpr h)).exists
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (Ring.cube_card_pos p.2.2 (zone Δ p.1).center
    (zone Δ p.1).width)
  exact hp i hi

theorem sample_phase (Δ : ℝ) : Tendsto Prod.fst (sample q Δ) q.phase := by
  refine tendsto_iff_forall_eventually_mem.mpr fun s hs => sample_iff.mpr ?_
  filter_upwards [hs] with p hp i _
  exact hp

theorem sample_stage (Δ : ℝ) :
    Tendsto (fun p : Pick => p.1.2) (sample q Δ) (stage q.main : Filter Stage) :=
  q.stage_limit.comp (sample_phase q Δ)

theorem sample_region (Δ : ℝ) : ∀ᶠ p in sample q Δ, 0 < p.1.1 ∧
    point p.1.2.2 p.2 ∈ (zone Δ p.1.1).region :=
  sample_iff.mpr ((Layers.phase_region q Δ).mono fun _ h i hi => ⟨h.1,h.2 i hi⟩)

theorem sample_point (Δ : ℝ) :
    Tendsto (fun p : Pick => point p.1.2.2 p.2) (sample q Δ) Pole.inward :=
  Pole.inward_shell (Δ := Δ)
    ((q.radius_limit.comp (sample_phase q Δ)).mono_right q.radial_le)
    ((sample_region q Δ).mono fun _ hp => hp.2)

theorem price_pos_at (Γ : Ring.Gauge) : ∀ᶠ p in sample q 0, 0 < priceAt Γ p.1.2 p.2 :=
  (sample_region q 0).mono fun _ hp => Lower.zone_pos_at (Γ := Γ) hp.1 hp.2

private theorem weighted_thin_of (Γ : Ring.Gauge)
    (hs : Tendsto Γ.radial (𝓝[>] 0) atTop) :
    Layers.Thin q.main (sample q 0) (fun p => p.1.2) (weightedAt Γ) where
  stage := sample_stage q 0
  pos := (price_pos_at q Γ).mono fun p hp =>
    smul_nonneg (inv_nonneg.mpr hp.le) (Cloud.atom_nonneg p.2)
  small := by
    have hv := (sample_point q 0).mono_right Pole.inward_le
    have hr : Tendsto (fun p : Pick => radius (0 - point p.1.2.2 p.2)) (sample q 0)
        (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
      · simpa only [Function.comp_def,sub_zero,show radius 0 = 0 by simp [radius]] using
          (radius_continuous.tendsto _).comp ((hv.mono_right nhdsWithin_le_nhds).const_sub 0)
      filter_upwards [hv.eventually self_mem_nhdsWithin] with p hp
      exact radius_pos (sub_ne_zero.mpr (Ne.symm hp))
    exact (hs.comp hr).inv_tendsto_atTop.congr fun p => (weighted_mass_at Γ p).symm
  near := by
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.mp ((sample_point q 0).mono_right nhdsWithin_le_nhds) ε hε]
      with p hp i hi
    have he : i ∈ (atom p.2).support := Finsupp.support_smul hi
    rw [atom,Finsupp.support_single _ one_ne_zero,Finset.mem_singleton] at he
    rw [dist_zero_right] at hp
    exact he.symm ▸ hp.le

theorem weighted_thin_at {ν : State} {z : UnitFn} {Γ : Ring.Gauge} (h : Ring.Control ν z Γ) :
    Layers.Thin q.main (sample q 0) (fun p => p.1.2) (weightedAt Γ) :=
  weighted_thin_of q Γ h.singular

theorem price_pos (Δ : ℝ) : ∀ᶠ p in sample q Δ, 0 < price Δ p.1.2 p.2 :=
  price_pos_at q (Ring.homogeneous Δ)

theorem weighted_thin {Δ : ℝ} (hd : 1/2 < Δ) (_hu : Δ ≤ 3/4) :
    Layers.Thin q.main (sample q Δ) (fun p => p.1.2) (weighted Δ) :=
  weighted_thin_of q (Ring.homogeneous Δ)
    (tendsto_rpow_neg_nhdsGT_zero (by linarith only [hd] : -2 * Δ < 0))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Lift
