module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Odd.Ready
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Profile
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd.Choice

/-! The record condition on the gauge supplies both a
shell profile and the small rate ratio needed by one insertion. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Odd

open Collision QFTInfra.Foundation Filter
open Collision.Ring (Gauge ProfileAt shell_radius_at)
open Critical.Interaction (radius)
open Collision.Odd (radius_small_at)
open scoped Topology

variable {ν : Path} {z : UnitFn} {Γ : Gauge} {C r ε η : ℝ}

theorem sixteenth (h : Control ν z Γ) (hr : 0 < r) :
    Γ.rate (r/16) ≤ 256 * Γ.rate r := by
  rw [show r/16 = r/4/4 by ring]
  linarith only [h.quarter hr,h.quarter (by positivity : 0 < r/4)]

private theorem shell_profile_of (hs : Γ.rate (r/16) ≤ 256 * Γ.rate r) (hC : 256 ≤ C)
    (x : Point 2) {e : Point 2} (he : ‖e‖ = 1) (hr : 0 < r) (hc : Γ.Comparable r C) :
    ProfileAt Γ C r (Γ.shell x e r) := by
  refine ⟨hr, div_pos hr (by norm_num), ?_,
    hs.trans (mul_le_mul_of_nonneg_right hC (Γ.pos hr).le)⟩
  intro y hy
  obtain ⟨h₁,h₂⟩ := shell_radius_at he hr hy
  have hp : 0 < radius (x - y) := lt_of_lt_of_le (by positivity) h₁
  have hk := Γ.positive hp
  change 0 ≤ (Γ.radial (radius (x-y)))⁻¹ ∧
    (Γ.radial (radius (x-y)))⁻¹ * Γ.rate r ≤ C
  refine ⟨(inv_pos.mpr hk).le, ?_⟩
  rw [mul_comm, ← div_eq_mul_inv, div_le_iff₀ hk]
  exact hc hp (by linarith only [h₂,hr])

theorem shell_profile_at {ν : Path} {z : UnitFn} (h : Control ν z Γ) (hC : 256 ≤ C)
    (x : Point 2) {e : Point 2} (he : ‖e‖ = 1) {r : ℝ} (hr : 0 < r)
    (hc : Γ.Comparable r C) : ProfileAt Γ C r (Γ.shell x e r) :=
  shell_profile_of (sixteenth h hr) hC x he hr hc

theorem record_radius {ν : Path} {z : UnitFn} {Γ : Ring.Gauge}
    (h : Control ν z Γ) (hε : 0 < ε) (hη : 0 < η) {δ : ℝ} (hδ : 0 < δ) :
    ∃ r : ℝ, 0 < r ∧ r ≤ δ ∧ Γ.Comparable r 16 ∧
      16 * r ≤ ε ∧ Γ.rate ε ≤ η * Γ.rate r ∧ Γ.rate ε / Γ.rate r ≤ η := by
  obtain ⟨t,ht,hs,hp,_⟩ := ((show ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r from self_mem_nhdsWithin).and
    (radius_small_at Γ h.small hε hη)).exists
  obtain ⟨r,hr,hm,hc⟩ := h.record (lt_min ht hδ)
  obtain ⟨hrt,hri⟩ := le_min_iff.mp hm
  have he := hp.trans (mul_le_mul_of_nonneg_left (h.anti hr hrt) hη.le)
  exact ⟨r,hr,hri,hc,by linarith only [hs,hrt],he,(div_le_iff₀ (Γ.pos hr)).mpr he⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Odd
