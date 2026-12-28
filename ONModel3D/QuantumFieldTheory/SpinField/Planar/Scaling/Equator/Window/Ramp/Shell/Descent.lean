module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Charge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Panel
import Mathlib.Tactic.Linarith

/-! Backward construction of an auxiliary panel. The old record is kept
unchanged, with the same precision scale, throughout the recursion. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell

open MeasureTheory Finset StatisticalMechanics UniqueCFT.Entropy
open Critical NonGaussian
open LayerBridge.Surface (InRegion)
open Stress.Fixed.Construction.Displacement.Report


namespace Auxiliary

variable {ν μ : Channel.State} {X Z : ℝ} {U : Finset Site} {D : Finset Label}
    {c : Site} {r B : ℕ} {d : Rate}

theorem Splits.panel (hs : Splits ν X U D c r d Z) (hν : InRegion betaChi U ν)
    (hu : neighborhood (ball c r 2) ⊆ U) (hd : sites D ⊆ U)
    (hc : 72 * |betaChi| ≤ d.C) (hx : 0 < X) (hb : 0 < B) (hbr : B ≤ r)
    (hm : X ≤ susceptibility μ B)
    (n : ℕ) (g : Gap c r ∅) (hq : g.Q ⊆ U) (hz : Z ≤ ratio r n)
    (h : Ready d r g.width (ratio r n)) :
    ∃ Y : Panel, Y.Fits g.band (ratio r n ^ (32 * d.p)) ∧
      error ν X U D g Y ≤ d.limit (ratio r n) ∧
      (ratio r n ^ (4 * d.p) ≤ r → fee ν X U D g Y ≤ d.C * ratio r n ^ d.α) := by
  induction n using Nat.strong_induction_on generalizing g with
  | ind n ih =>
    by_cases hr : ratio r n ^ (4 * d.p) ≤ r
    · obtain ⟨m, hp, hl, hw⟩ := h.child hr
      have he := h.next g.width_pos hl hw hr
      have h1 : 1 ≤ ratio r n := by linarith [h.two]
      have hz' := hz.trans ((le_self_pow₀ h1 (by decide : (2:ℕ) ≠ 0)).trans hl)

      have hq' : g.left.Q ⊆ U := by
        have hk := (ball_mono g.two).trans ((subset_neighborhood _).trans hu)
        exact union_subset hq (sdiff_subset.trans (sdiff_subset.trans hk))
      obtain ⟨L, hL, el, _⟩ := ih m hp g.left hq' hz' (by rw [g.left_width]; exact he)
      obtain ⟨R, hR, er, _⟩ := ih m hp g.right hq hz' (by rw [g.right_width]; exact he)
      obtain ⟨Ω, inst, t, ht⟩ := hs g n hq h hz hr
      have hc' := ht (fresh L D) (fresh R D)
        (fresh_fits (Panel.relax hL (h.cap hl hw)) D)
        (fresh_fits (Panel.relax hR (h.cap hl hw)) D)
        (by rw [fresh_read]; exact disjoint_sdiff)
        (by rw [fresh_read]; exact disjoint_sdiff)
      obtain ⟨Y, hy, hf, ey⟩ := t.select (hν _ (Subset.refl _)).window hc'
        (by linarith [h.power]) (fresh_fits hL D).1 (fresh_fits hR D).1
      simp only [error, fresh_union] at ey
      have hp' := pow_le_pow_right₀ h1 (by omega : d.p ≤ 32 * d.p)
      exact ⟨Y, Panel.relax hy hp',
        ey.trans ((add_le_add (add_le_add el er) le_rfl).trans (h.join hl)), fun _ => hf⟩
    · exact ⟨_, g.screen_fits h, terminal g hν hu hq hd hc hx hb hbr hm h (le_of_not_ge hr),
        fun h' => (hr h').elim⟩


/-- One macroscopic length x chooses the common dyadic scale for the
fee estimate and the conditional residual. -/
theorem Splits.start (hs : Splits ν X U D c r d Z) (hν : InRegion betaChi U ν)
    (hu : neighborhood (ball c r 2) ⊆ U) (hd : sites D ⊆ U)
    (hc : 72 * |betaChi| ≤ d.C) (hx : 0 < X) (hb : 0 < B) (hbr : B ≤ r)
    (hm : X ≤ susceptibility μ B)
    (g : Gap c r ∅) (hq : g.Q ⊆ U) {x : ℝ} (ht : d.H ≤ x)
    (hz : Z ≤ x) (hw : (1 / g.width) ^ d.p ≤ x) (hr : (2*x) ^ (4*d.p) ≤ (r : ℝ)) :
    (∃ Y : Panel, Y.Fits g.band ((2*x) ^ (32*d.p)) ∧ Disjoint D Y.read ∧
      error ν X U D g Y ≤ d.limit x) ∧
    price ν X U D g g.Q ≤ d.C * (2*x) + d.limit x := by
  have h1 : 1 ≤ x := by linarith [d.two]
  have h2 : 1 ≤ 2*x := by linarith
  have h3 : x ≤ r := (show x ≤ 2*x by linarith).trans
    ((le_self_pow₀ h2 (by have := d.degree; omega)).trans hr)
  obtain ⟨n, hN, hN'⟩ := choose_ratio (by linarith : 0 < x) h3
  have hn := h1.trans hN
  have hm' := (pow_le_pow_left₀ (by linarith : 0 ≤ ratio r n) hN'.le (4 * d.p)).trans hr
  have he : Ready d r g.width (ratio r n) :=
    ⟨ht.trans hN, (pow_le_pow_right₀ hn (by omega : d.p ≤ 4*d.p)).trans hm', hw.trans hN⟩
  obtain ⟨Y, hy, ey, fy⟩ := hs.panel hν hu hd hc hx hb hbr hm n g hq (hz.trans hN) he

  have hp : 0 < x := by linarith
  have e' := ey.trans (show d.limit (ratio r n) ≤ d.limit x from
    div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hp _)
      (Real.rpow_le_rpow hp.le hN d.pos.le))
  constructor
  · refine ⟨fresh Y D, fresh_fits (Panel.relax hy (pow_le_pow_left₀
      (by linarith) hN'.le _)) D, by rw [fresh_read]; exact disjoint_sdiff, ?_⟩
    rwa [error, fresh_union]
  · have hf := (fy hm').trans (mul_le_mul_of_nonneg_left
      ((Real.rpow_le_self_of_one_le hn d.small).trans hN'.le) (by linarith [d.constant]))
    exact (reveal (submodular (hν _ (Subset.refl _)).window X) (truth_read g.P Y)
      (truth g.Q) D).trans (add_le_add hf e')

end Auxiliary

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell
end
