module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Chart
import Mathlib.Tactic.Linarith

/-! Recovering a true quadratic reading after constant clipping.
Use the reciprocal frame for the first change, a common height for
both remaining changes, and exhaustion only from the inside. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Chart

open UniqueCFT.Geometry Wedge Sector Sector.Transfer Filter Set
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {N : Network E} (h : Chart N) {x : E} {c t z : ℝ}

include h

private theorem panel_endpoint (p : Panel) (hq : Admits N x p.Q)
    (ha : Admits N x (const p.c)) {U : Region}
    (hu : cone p.Q ⊆ U ∧ U ⊆ cone (const p.c)) : Endpoint (N U) x :=
  Endpoint.between hq ha (h.mono hu.1) (h.mono hu.2)

theorem both (p : Panel) (hq : Admits N x p.Q) (ha : Admits N x (const p.c)) :
    height N x p.both + height N x p.Q =
      height N x (p.Q - p.change) + height N x (p.Q - p.other.change) := by
  have hl := p.tent_le_pair.trans p.pair_le_Q
  have hr := p.other.tent_le_pair.trans p.other.pair_le_Q
  have he := h.scalar p.hc p.ht p.both_corners
    (h.panel_endpoint p hq ha (p.band_of_le p.both_lower p.both_upper))
    (h.panel_endpoint p hq ha (p.band_of_le (p.lower_change hl) (p.change_le _)))
    (h.panel_endpoint p hq ha (p.band_of_le (p.other.lower_change hr) (p.other.change_le _)))
    (h.panel_endpoint p hq ha (p.band_of_le (p.lower hl) le_rfl))
  have hv : sector (p.Q - p.other.change) p.t⁻¹ = cone (p.Q - p.other.change) :=
    p.other.sector_Q_change
  rw [p.sector_both, p.sector_Q, p.sector_Q_change, hv] at he
  exact he

/-- The scalar gain is evaluated in the original frame. In particular
the two intermediate half profiles use precisely the same cutoff. -/
theorem gain (p : Panel) (hq : Admits N x p.Q) (ha : Admits N x (const p.c)) :
    height N x (p.Q - p.change) - height N x p.Q =
      height N x (p.tent - p.change) - height N x p.tent := by
  have hm := h.panel_endpoint p hq ha p.band_half_change
  have hn := h.panel_endpoint p hq ha p.band_half
  have hp := h.between ha hq (p.lower_change p.tent_le_pair) ((p.change_le _).trans p.pair_le_Q)
  have hr := h.between ha hq (p.lower p.tent_le_pair) p.pair_le_Q
  have h₁ := h.scalar p.hc p.ht p.first hm
    (by rw [p.sector_pair_change]; exact hp) hn (by rw [p.sector_pair]; exact hr)
  have h₂ := h.scalar p.hc p.ht p.second (h.panel_endpoint p hq ha p.band_tent_change)
    hm (h.panel_endpoint p hq ha p.band_tent) hn
  rw [p.sector_pair_change, p.sector_pair] at h₁
  rw [h.removes (inv_pos.mpr p.ht) p.bounded_tent_change,
    h.removes (inv_pos.mpr p.ht) p.bounded_tent] at h₂
  obtain ⟨_, _, _, _, _, _, _, hc, ht, fa, fb, fc, fd, k, ea, eb, ec, ed⟩ := p.swap
  have h₃ := h.reframe hc ht k fa fb fc fd ea eb ec ed hp
    (h.between ha hq (p.lower_change (p.tent_le_pair.trans p.pair_le_Q)) (p.change_le _)) hr hq
  unfold height at h₃ ⊢
  linarith only [h₁, h₂, h₃]

omit h in
private theorem flat_cover (hc : 0 < c) (ht : 0 < t) (z : ℝ) :
    Covers (sector (const c) t⁻¹) (fun n => cone (expanding hc ht z n).both) := by
  intro p hp
  have hs : Fits c t z (const c) :=
    ⟨continuous_const, fun _ => le_rfl, (Fits.roof ht c z).lower⟩
  obtain ⟨m, hm⟩ := hs.exists_trim ht hp
  obtain ⟨_, R, _, hr⟩ := trim_compact c t z m (const c)
  refine ⟨_, isOpen_cone _, hm.1, ?_⟩
  filter_upwards [eventually_flat hc ht z (R + |z|)] with n hn
  apply cone_anti
  intro y
  by_cases hy : R ≤ |y - z|
  · rw [hr y (.inr hy)]
    exact (expanding hc ht z n).both_upper y
  · rw [hn y (by linarith only [hy, abs_sub_abs_le_abs_sub y z])]
    exact (hs.trimmed m).lower y

theorem flattened (hc : 0 < c) (ht : 0 < t) (hq : Admits N x (parabola t z c))
    (ha : Admits N x (const c)) :
    Tendsto (fun n => height N x (expanding hc ht z n).both) atTop
      (𝓝 (height N x (const c))) := by
  have hu := h.inside (isOpen_sector _ _) (fun _ => isOpen_cone _) (flat_cover hc ht z)
  have hm : const c ∈ Level.bounded :=
    ⟨continuous_const, c, c, hc, fun _ => ⟨le_rfl, le_rfl⟩⟩
  rw [h.removes (inv_pos.mpr ht) hm] at hu
  exact hu.form_limit (fun n => h.mono (cone_anti (expanding hc ht z n).both_upper))
    (fun n => h.mono (cone_anti (expanding hc ht z n).both_lower))
    (Endpoint.finite hq) (Endpoint.finite ha)

theorem clipped (hv : Cone.ProfileValue Level.bounded (height N x))
    (hc : 0 < c) (ht : 0 < t) (hq : Admits N x (parabola t z c))
    (ha : Admits N x (const c)) : Clipped (height N x) (parabola t z c) := by
  refine clipped_of_exhaustion hc ht z hv ?_ (h.flattened hc ht hq ha) ?_
  · filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop c)] with n hn
    have hl : const c ≤ clip (parabola t z c) n := fun y =>
      le_min ((Fits.roof ht c z).lower y) (hn.trans (le_add_of_nonneg_right one_pos.le))
    have hu : clip (parabola t z c) n ≤ parabola t z c := fun _ => min_le_left _ _
    exact h.anti (h.between ha hq hl hu) hq hu
  · intro m
    let p := expanding hc ht z m
    filter_upwards [tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop (p.c + p.t * p.m ^ 2))] with n hn
    exact p.both_gain hv (h.gain p hq ha) (h.gain p.other hq ha) (h.both p hq ha)
      (hn.trans (le_add_of_nonneg_right one_pos.le))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Chart
end
