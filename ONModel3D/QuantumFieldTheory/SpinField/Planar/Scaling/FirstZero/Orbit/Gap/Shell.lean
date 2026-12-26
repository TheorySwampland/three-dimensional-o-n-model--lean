module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Leg.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Layers.General
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Leg.Bound
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Layers.Site
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Layers.Slope
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Gap.Shell.Average
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Lower.Linear
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Lower.Transfer.Weighted

/-! A strict improvement on a fixed angular patch is enough for the
slope. The patch contains a uniform fraction of the sampled shell at
each returning radius, before the outer limit in the radius is taken. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Gap

open Collision Filter QFTInfra.Foundation
open Cloud (Stage atom)
open NonGaussian.Harmonic.Spatial (point)
open Pole (tip)
open Lower (ref shortAt zone)

theorem shell_strict_at {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2}
    {Γ : Ring.Gauge} {q : Cycle} (h : SelectedAt ν S z μ Γ q)
    {θ : Point 2} {κ δ : ℝ} (ht : dist θ tip < 1/128) (hk : 0 < κ) (hd : 0 < δ)
    (he : ∀ᶠ r in (q.radial : Filter ℝ), ∀ v : Point 2, dist v (r • θ) < r*δ →
      Leg.legAt q.main ν z Γ tip v ≤ 2 - κ) :
    q.slopeAt ν z Γ < 2 := by
  let σ := min (δ/4) (1/128)
  have hs : 0 < σ := lt_min (by positivity) (by norm_num)
  have hd' : 2*σ < δ := by linarith only [hd, show σ ≤ δ/4 from min_le_left ..]
  let ε := σ^3 * κ / 2
  have hε : 0 < ε := by unfold ε; positivity
  have hl : ∀ᶠ p in q.phase, -1 ≤ ref ν z p.2 (shortAt Γ p.1 p.2) ∧
      ref ν z p.2 (shortAt Γ p.1 p.2) ≤ 2 + ε - σ^3 * κ := by
    refine eventually_curry_iff.mpr ?_
    have hr' : ∀ᶠ r in (q.radial : Filter ℝ), r ≤ 1/2 :=
      q.radial_zero.eventually_le_const (by norm_num)
    filter_upwards [q.radial_pos, hr', he] with r hr hr' he
    have hb (x : Point 2) (hx : x ∈ (zone 0 r).region) :=
      Leg.leg_bound_at h.toSampleAt (Leg.unit_tip_at h.toSampleAt) (Lower.zone_ne hr hx)
    let F (a : Stage) (i : Site) := ref ν z a (atom i) / Γ.kernel 0 (point a.2 i)
    have ha := Shell.average q.main (Δ := 0) ht hr hs (min_le_right ..) hd' hk hε
      (F := F) hb he (by
        intro x hx i hi
        have hx' := Lower.zone_time hr hx
        exact Layers.ref_atom_at h.toSampleAt hi (by linarith only [hx'.1,hr])
          (by linarith only [hx'.2,hr']))
    filter_upwards [ha] with a ha
    simp only [Lower.ref_sum ν z a (shortAt Γ r a), Lower.sum_short_at]
    exact ha
  refine (q.phase_bounded hl).2.2.trans_lt ?_
  unfold ε
  linarith only [mul_pos (pow_pos hs 3) hk]

theorem shell_strict {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2}
    {Δ : ℝ} {q : Cycle} (h : Selected ν S z μ Δ q)
    {θ : Point 2} {κ δ : ℝ} (ht : dist θ tip < 1/128) (hk : 0 < κ) (hd : 0 < δ)
    (he : ∀ᶠ r in (q.radial : Filter ℝ), ∀ v : Point 2, dist v (r • θ) < r*δ →
      Leg.leg q.main ν z Δ tip v ≤ 2 - κ) :
    q.slope ν z Δ < 2 := by
  rw [← Layers.slope_power]
  exact shell_strict_at h.general ht hk hd he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Gap
