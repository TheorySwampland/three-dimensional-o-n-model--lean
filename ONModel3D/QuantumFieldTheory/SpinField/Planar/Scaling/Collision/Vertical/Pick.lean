module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Vertical.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Vertical.General
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Lower.Unit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Pole.Highest.Pair
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Point.Select
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Cube

/-! A selected site may vary throughout the shell at each stage.
The reciprocal price gives a thin window. Its edge has unit limit
uniformly over the shell before the radius decreases. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Vertical

open Filter QFTInfra.Foundation
open Cloud (Stage cluster mesh_limit cluster_le atom)
open Lower (zone phase radial_pos edge)
open NonGaussian.Harmonic.Spatial (point)
open scoped Topology

instance (Δ : ℝ) : (sample Δ).NeBot := by
  refine neBot_iff.mpr fun h => ?_
  obtain ⟨p, hp⟩ := (sample_iff.mp (eventually_false_iff_eq_bot.mpr h)).exists
  obtain ⟨i, hi⟩ := Finset.card_pos.mp (Ring.cube_card_pos p.2.2 (zone Δ p.1).center
    (zone Δ p.1).width)
  exact hp i hi

theorem sample_phase (Δ : ℝ) : Tendsto Prod.fst (sample Δ) phase := by
  refine tendsto_iff_forall_eventually_mem.mpr fun s hs => sample_iff.mpr ?_
  filter_upwards [hs] with p hp i _
  exact hp

theorem sample_stage (Δ : ℝ) :
    Tendsto (fun p : Pick => p.1.2) (sample Δ) (cluster : Filter Stage) :=
  Lower.stage_limit.comp (sample_phase Δ)

theorem sample_region (Δ : ℝ) : ∀ᶠ p in sample Δ, 0 < p.1.1 ∧
    point p.1.2.2 p.2 ∈ (zone Δ p.1.1).region := by
  refine sample_iff.mpr (eventually_curry_iff.mpr ?_)
  filter_upwards [radial_pos] with r hr
  have hw : 0 < (zone Δ r).width := div_pos hr (by norm_num)
  filter_upwards [(mesh_limit.mono_left cluster_le).eventually ((zone Δ r).in_region hw)]
    with a ha i hi
  exact ⟨hr, ha i hi⟩

theorem sample_point (Δ : ℝ) :
    Tendsto (fun p : Pick => point p.1.2.2 p.2) (sample Δ) Pole.inward :=
  Pole.inward_shell (Δ := Δ)
    ((Lower.radius_limit.comp (sample_phase Δ)).mono_right Lower.radial_le)
    ((sample_region Δ).mono fun _ hp => hp.2)

theorem price_pos (Δ : ℝ) : ∀ᶠ p in sample Δ, 0 < price Δ p.1.2 p.2 :=
  (sample_region Δ).mono fun _ hp => Lower.zone_pos hp.1 hp.2

theorem weighted_mass_at (Γ : Ring.Gauge) (p : Pick) :
    Lower.mass (weightedAt Γ p) = (priceAt Γ p.1.2 p.2)⁻¹ := by
  rw [Lower.mass, weightedAt, Cloud.sum_smul, Cloud.sum_atom, mul_one]

theorem weighted_mass (Δ : ℝ) (p : Pick) : Lower.mass (weighted Δ p) = (price Δ p.1.2 p.2)⁻¹ :=
  weighted_mass_at (Ring.homogeneous Δ) p

theorem weighted_thin {Δ : ℝ} (hd : 1/2 < Δ) (_hu : Δ ≤ 3/4) :
    Lower.Thin (sample Δ) (fun p => p.1.2) (weighted Δ) where
  stage := sample_stage Δ
  pos := (price_pos Δ).mono fun p hp => smul_nonneg (inv_nonneg.mpr hp.le) (Cloud.atom_nonneg p.2)
  small := by
    have ht := Pole.tendsto_inv_origin (by linarith only [hd] : 0 < Δ)
      ((sample_point Δ).mono_right nhdsWithin_le_nhds)
    exact ht.congr fun p => (weighted_mass Δ p).symm
  near := by
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.mp ((sample_point Δ).mono_right nhdsWithin_le_nhds) ε hε]
      with p hp i hi
    have he : i ∈ (atom p.2).support := Finsupp.support_smul hi
    rw [atom, Finsupp.support_single _ one_ne_zero, Finset.mem_singleton] at he
    rw [dist_zero_right] at hp
    exact he.symm ▸ hp.le

theorem weighted_edge_at (ν : State) (z : UnitFn) (Γ : Ring.Gauge) (p : Pick) :
    edge ν z p.1.2 (weightedAt Γ p) = edge ν z p.1.2 (atom p.2) / priceAt Γ p.1.2 p.2 := by
  rw [Lower.edge_sum, weightedAt, Cloud.sum_smul, Cloud.sum_atom, inv_mul_eq_div]

theorem weighted_edge (ν : State) (z : UnitFn) (Δ : ℝ) (p : Pick) :
    edge ν z p.1.2 (weighted Δ p) = edge ν z p.1.2 (atom p.2) / price Δ p.1.2 p.2 :=
  weighted_edge_at ν z (Ring.homogeneous Δ) p

theorem weighted_unit {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ : ℝ}
    (h : Input ν S z μ Δ) (hg : GridLimit ν z (powerKernel Δ)) (hu : UnitCovariance μ Δ) :
    Tendsto (fun p => edge ν z p.1.2 (weighted Δ p)) (sample Δ) (𝓝 1) := by
  refine tendsto_iff_forall_eventually_mem.mpr fun s hs =>
    sample_iff.mpr (eventually_curry_iff.mpr ?_)
  filter_upwards [radial_pos] with r hr
  refine Cloud.eventual_uniform (S := fun a => (zone Δ r).sites a.2)
    (H := fun a i => edge ν z a (weighted Δ ((r,a),i)) ∈ s) fun i hi => ?_
  obtain ⟨x, hx, ht⟩ := Lower.zone_compact hr hi
  filter_upwards [(Lower.edge_atom h hg hu ht (Lower.zone_ne hr hx)).eventually hs] with a ha
  rw [weighted_edge ν z Δ ((r,a),i a)]
  exact ha

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Vertical
