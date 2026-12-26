module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Layers.General
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Layers.Separate
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Layers.Cap.Geometry
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Layers.Thin

/-! At a fixed finite family of radii the least radius sets a positive
distance to a separating plane. The stage limit already vanishes before
the family of radii varies. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Layers

open Collision Filter
open Lower (direct mix mixAt)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2}
    {Γ : Ring.Gauge} {Δ : ℝ} {q : Cycle}

theorem mix_cap_at (h : SelectedAt ν S z μ Γ q) {c : ℝ} (hp : 0 < c) (p n : List Bool)
    (hz : unitReading μ (p.count true) = 0) :
    Tendsto (fun t => (direct ν z c t.2 (mixAt Γ t.1 t.2) p n).re) q.spread (𝓝 0) := by
  have hr : ∀ᶠ r in (q.radial : Filter ℝ), 0 < r ∧ r < c/8 :=
    q.radial_pos.and (q.radial_zero.eventually_lt_const (by positivity : 0 < c/8))
  have ht := mix_thin_at q h.control
  have hm := ht.small.eventually_le_const zero_lt_one
  refine Tendsto.curry (f := fun B a => (direct ν z c a (mixAt Γ B a) p n).re) ?_
  filter_upwards [q.tendsto_card.eventually (eventually_gt_atTop 0), q.fan_all hr,
    eventually_curry_iff.mp ht.pos, eventually_curry_iff.mp hm,
    eventually_curry_iff.mp (mix_region_at q Γ)] with B hB he hnonneg hm' ha
  have hn : B.Nonempty := Finset.card_pos.mp hB
  let δ := B.min' hn / 16
  obtain ⟨hpos,hsmall⟩ := he _ (B.min'_mem hn)
  have hδ : 0 < δ := div_pos hpos (by norm_num)
  have hle : δ ≤ c/16 := by unfold δ; linarith only [hp, hsmall]
  have hd : ∀ r ∈ B, 16*δ ≤ r ∧ r < c/8 := by
    intro r hmem
    refine ⟨?_, (he r hmem).2⟩
    unfold δ
    linarith only [B.min'_le r hmem]
  have hs := Cap.separated_at p n hδ hle hd hnonneg hm' ha
  exact (cap_of_separated_at h.toSampleAt hz hδ hδ hs).congr fun a =>
    congrArg Complex.re (Lower.Cap.direct_eq_at ν z c Γ B p n a).symm

theorem mix_cap (h : Selected ν S z μ Δ q) {c : ℝ} (hp : 0 < c) (p n : List Bool)
    (hz : unitReading μ (p.count true) = 0) :
    Tendsto (fun t => (direct ν z c t.2 (mix Δ t.1 t.2) p n).re) q.spread (𝓝 0) :=
  mix_cap_at h.general hp p n hz

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Layers
