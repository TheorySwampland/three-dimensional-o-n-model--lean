module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Middle.Schedule
import Mathlib.Tactic.Linarith

/-! Sum the prices of the prescribed passes. The final exposed
region contains the entire middle increment, so restriction of
the charge preserves the bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Middle

open Set Real Biarc Tip
open Loop (patch)
open Refined.Cell (Seam rim_union rim_inter)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Entropy.PulseWord.Algebra
open scoped RealInnerProductSpace ENNReal Pointwise
open scoped Classical

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {ξ : ℝ → H} {x : H} {a : Axis}
    {θ r q w t u h d L k : ℝ} {B : ℝ × ℝ → ℝ≥0∞}

local notation "𝓜" => planeNet G.net

namespace Plan

variable {w₀ : ℝ} (p : Plan θ r q w₀ w h d L)
    (m : Seamless (planeNet G.net)) (hr : Corner.Rotations G ξ) (v : Vacuum x)
    (hb : Rail.Pays x (planeNet G.net) (4*w₀) w₀ (L*d) (L*d) 1 B)
    (hc : Rail.Pays x (planeNet G.net) (4*w) w (L*d) (L*d) 1 B)

include p m hr v hb hc

theorem cost (n : ℕ) :
    chargeAt x (𝓜 (tube (θ,r) 0 h)) (𝓜 (view θ r q h d (point q r w₀ w n)))
      (𝓜 (remote (θ,r) h d)) ≤ ∑ _ ∈ Finset.range (n+1), B (θ,r) := by
  induction n with
  | zero =>
    obtain ⟨hi,_,ha⟩ := p.start
    have hh := ha.read m hr hb hi
    rw [view_first] at hh
    simpa only [Finset.sum_range_succ,Finset.range_zero,Finset.sum_empty,zero_add] using hh
  | succ n ih =>
    obtain ⟨_,ha⟩ := p.next n
    have ht : (θ,r) ∈ patch := ⟨p.angle,p.radius⟩
    have hv : view θ r q h d (point q r w₀ w n) ⊆
        view θ r q h d (point q r w₀ w (n+1)) :=
      view_mono (p.advances n).2.1
    have hi : tube (θ,r) 0 h ⊆ view θ r q h d (point q r w₀ w n) := subset_union_left
    have hx : Apart (𝓜 (view θ r q h d (point q r w₀ w (n+1)))) (𝓜 (remote (θ,r) h d)) := (tube_remote (h := h) (d := d) m ht).mono (m.planar.isotone
      (view_tube (θ := θ) (r := r) (h := h) (q := q) (t := point q r w₀ w (n+1)) p.next_step.time.le)) le_rfl
    rw [Finset.sum_range_succ]
    exact (chargeAt_subadditive v.unit hx (m.planar.isotone hi)
      (m.planar.isotone hv)).trans (add_le_add ih (ha.read m hr hc (p.advances n).2.1))

theorem center_cost {n : ℕ} (hn : 2 ≤ n*stride q w) {q' : ℝ} (hq : q ≤ q') :
    Tip.middle x 𝓜 h d q' (θ,r) ≤ ∑ _ ∈ Finset.range (n+1), B (θ,r) := by
  have he := p.cost m hr v hb hc n
  rw [p.end_point hn] at he
  have ht : (θ,r) ∈ patch := ⟨p.angle,p.radius⟩
  have hh := p.next_step.time.le
  have hv : front (θ,r) h d (2*q') ⊆ view θ r q h d (last q r) :=
    (front_anti _ _ _ (mul_le_mul_of_nonneg_left hq (by norm_num : (0:ℝ) ≤ 2))).trans
      (view_last p.angle p.radius ⟨p.next_step.positive,p.next_step.small⟩ p.short.1
        ⟨p.next_step.time,by linarith only [p.next_step.short_time]⟩ p.next_step.slower)
  have hp : tube (θ,r) 0 h ⊆ view θ r q h d (last q r) := subset_union_left
  have hx : Apart (𝓜 (view θ r q h d (last q r))) (𝓜 (remote (θ,r) h d)) := (tube_remote (h := h) (d := d) m ht).mono (m.planar.isotone
    (view_tube (θ := θ) (r := r) (h := h) (q := q) (t := last q r) hh)) le_rfl
  exact (chargeAt_le_of_interval v.unit le_rfl (m.planar.isotone hv)
    (hx.mono (m.planar.isotone hp) le_rfl) hx).trans he

end Plan

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Middle
end
