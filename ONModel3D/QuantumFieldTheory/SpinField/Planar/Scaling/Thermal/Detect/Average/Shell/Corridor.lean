module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Descent
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Corridor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Input
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Shell.Panel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Shell.Cut
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Shell.Stage
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Shell.Power
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Shell.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Shell.Charge
import Mathlib.Tactic.Linarith

/-! The first and last eighths of a height shell serve as the two
auxiliary gaps, in every row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Shell

open Scaling.Equator Scaling.Equator.Window Scaling.Equator.Window.Ramp
open Scaling.Equator.Window.Ramp.Shell

section

variable {β : ℝ}

open MeasureTheory Finset StatisticalMechanics UniqueCFT.Entropy
open Critical NonGaussian
open LayerBridge.Surface (InRegion)
open Stress.Fixed.Construction.Displacement.Report

namespace Auxiliary
open Scaling.Equator.Window.Ramp.Shell.Auxiliary

variable {ν μ : Channel.State} {X Z : ℝ} {U : Finset Site} {D : Finset Label}
    {c : Site} {r B : ℕ} {d : Rate}

theorem Splits.panel (hs : Splits ν X U D c r d Z) (hν : LayerBridge.Surface.InRegion β U ν)
    (hu : neighborhood (ball c r 2) ⊆ U) (hd : sites D ⊆ U)
    (hc : 72 * |β| ≤ d.C) (hx : 0 < X) (hb : 0 < B) (hbr : B ≤ r)
    (hm : X ≤ susceptibility μ B)
    (n : ℕ) (g : Gap c r ∅) (hq : g.Q ⊆ U) (hz : Z ≤ Ramp.ratio r n)
    (h : Ready d r g.width (Ramp.ratio r n)) :
    ∃ Y : Panel, Y.Fits g.band (Ramp.ratio r n ^ (32 * d.p)) ∧
      error ν X U D g Y ≤ d.limit (Ramp.ratio r n) ∧
      (Ramp.ratio r n ^ (4 * d.p) ≤ r → fee ν X U D g Y ≤ d.C * Ramp.ratio r n ^ d.α) := by
  induction n using Nat.strong_induction_on generalizing g with
  | ind n ih =>
    by_cases hr : Ramp.ratio r n ^ (4 * d.p) ≤ r
    · obtain ⟨m, hp, hl, hw⟩ := h.child hr
      have he := h.next g.width_pos hl hw hr
      have h1 : 1 ≤ Ramp.ratio r n := by linarith [h.two]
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
      obtain ⟨Y, hy, hf, ey⟩ := (Plan.select t) (hν _ (Subset.refl _)).window hc'
        (by linarith [h.power]) (fresh_fits hL D).1 (fresh_fits hR D).1
      simp only [error, fresh_union] at ey
      have hp' := pow_le_pow_right₀ h1 (by omega : d.p ≤ 32 * d.p)
      exact ⟨Y, Panel.relax hy hp',
        ey.trans ((add_le_add (add_le_add el er) le_rfl).trans (h.join hl)), fun _ => hf⟩
    · exact ⟨_, g.screen_fits h, terminal g hν hu hq hd hc hx hb hbr hm h (le_of_not_ge hr),
        fun h' => (hr h').elim⟩

/-- One macroscopic length x chooses the common dyadic scale for the
fee estimate and the conditional residual. -/
theorem Splits.start (hs : Splits ν X U D c r d Z) (hν : LayerBridge.Surface.InRegion β U ν)
    (hu : neighborhood (ball c r 2) ⊆ U) (hd : sites D ⊆ U)
    (hc : 72 * |β| ≤ d.C) (hx : 0 < X) (hb : 0 < B) (hbr : B ≤ r)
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
  have hm' := (pow_le_pow_left₀ (by linarith : 0 ≤ Ramp.ratio r n) hN'.le (4 * d.p)).trans hr
  have he : Ready d r g.width (Ramp.ratio r n) :=
    ⟨ht.trans hN, (pow_le_pow_right₀ hn (by omega : d.p ≤ 4*d.p)).trans hm', hw.trans hN⟩
  obtain ⟨Y, hy, ey, fy⟩ := (Splits.panel hs) hν hu hd hc hx hb hbr hm n g hq (hz.trans hN) he

  have hp : 0 < x := by linarith
  have e' := ey.trans (show d.limit (Ramp.ratio r n) ≤ d.limit x from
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

end

section

variable {β : ℝ}

open MeasureTheory Finset StatisticalMechanics UniqueCFT.Entropy
open Critical NonGaussian
open Stress.Fixed.Construction.Mesh.Height.Minimum (cube)
open Stress.Fixed.Construction.Displacement.Report

namespace Problem
open Scaling.Equator.Window.Ramp.Shell.Problem

variable {n B : ℕ} {M δ m : ℝ} (g : Problem n M δ m B)
    {ν : Channel.State} {d : Rate} {Z x : ℝ}

variable (β) in
/-- All old records covered by the same local plan estimates. -/
structure Setup (ν : Channel.State) (d : Rate) (Z x : ℝ) : Prop where
  state : Row β ν
  positive : 0 < B
  width : 0 < δ
  price : 72 * |β| ≤ d.C
  large : d.H ≤ x
  above : Z ≤ x
  sides : (8 / δ) ^ d.p ≤ x
  size : (2*x) ^ (4*d.p) ≤ (B : ℝ)
  localPlan : ∀ k : ℕ, ∀ u ∈ Stress.Fixed.Construction.Mesh.Height.Minimum.cube (Fin n),
    Auxiliary.Splits (Problem.μ β g) (boxSum ν B) g.W (g.seen k u) g.y g.R d Z

namespace Setup
open Scaling.Equator.Window.Ramp.Shell.Problem.Setup

variable {g} (h : (Problem.Setup β g) ν d Z x)

include h

theorem choose (k : ℕ) {u : Fin n → ℝ} (hu : u ∈ Stress.Fixed.Construction.Mesh.Height.Minimum.cube (Fin n))
    (G : Gap g.y g.R ∅) (hq : G.Q ⊆ g.W) (hw : δ / 8 ≤ G.width) :
    (∃ Y : Panel, Y.Fits G.band ((2*x) ^ (32*d.p)) ∧ Disjoint (g.seen k u) Y.read ∧
      Auxiliary.error (Problem.μ β g) (boxSum ν B) g.W (g.seen k u) G Y ≤ d.limit x) ∧
    Auxiliary.price (Problem.μ β g) (boxSum ν B) g.W (g.seen k u) G G.Q ≤ d.C * (2*x) + d.limit x := by
  have hd := h.width
  have ht : 1 / G.width ≤ 8 / δ :=
    (div_le_div_iff₀ G.width_pos hd).mpr (by linarith)
  exact Auxiliary.Splits.start (μ := ν) (h.localPlan k u hu) ((Problem.in_region (β := β) g) h.positive) (g.interior h.positive)
    (g.seen_local k u) h.price (Row.boxSum_pos h.state B)
    h.positive g.unit_le le_rfl G hq h.large h.above
    ((pow_le_pow_left₀ (by have := G.width_pos; positivity) ht _).trans h.sides)
    (h.size.trans (Nat.cast_le.mpr g.unit_le))

theorem initial (hn : 0 < n) {u : Fin n → ℝ} (hu : u ∈ Stress.Fixed.Construction.Mesh.Height.Minimum.cube (Fin n)) :
    (Problem.info β g) (boxSum ν B) 0 u ≤ d.C * (2*x) + d.limit x := by
  let i : Fin n := ⟨0,hn⟩
  have he : g.radius 0 = g.a i := g.radius_start i
  have hd := h.width
  have hl := g.layout.first i
  have hr := g.layout.width i
  have ht := g.layout.last i
  let G : Gap g.y g.R ∅ := ⟨1, g.radius 0, le_rfl, by linarith, by linarith, g.P, g.outer 0,
    g.P_inside, sdiff_disjoint, by simp, by simp⟩
  exact (h.choose 0 hu G sdiff_subset (by change δ / 8 ≤ g.radius 0 - 1; linarith)).2

theorem auxiliary (i : Fin n) {u : Fin n → ℝ} (hu : u ∈ Stress.Fixed.Construction.Mesh.Height.Minimum.cube (Fin n)) :
    let G := g.corridor h.width i
    ∃ L R : Panel, L.Fits G.left.band ((2*x) ^ (32*d.p)) ∧
      R.Fits G.right.band ((2*x) ^ (32*d.p)) ∧
      Disjoint (g.seen (i.val + 1) u) L.read ∧ Disjoint (g.seen (i.val + 1) u) R.read ∧
      (Problem.left β g) (boxSum ν B) i u L ≤ d.limit x ∧ (Problem.right β g) (boxSum ν B) i u R ≤ d.limit x := by
  intro G
  have hw : δ / 8 ≤ G.width / 8 := by
    exact div_le_div_of_nonneg_right (g.width_bound h.width i) (by norm_num)
  obtain ⟨L, hL, h₁, el⟩ := (h.choose (i.val + 1) hu G.left (g.leftQ_local h.width i)
    (by rw [Gap.left_width]; exact hw)).1
  obtain ⟨R, hR, h₂, er⟩ := (h.choose (i.val + 1) hu G.right sdiff_subset
    (by rw [Gap.right_width]; exact hw)).1

  refine ⟨L, R, hL, hR, h₁, h₂, ?_, ?_⟩
  · have hp : g.P ⊆ G.left.P := g.P_inside.trans (ball_mono (g.left_le h.width i))
    exact ((submodular ((Problem.resamples (β := β) g) h.positive) (boxSum ν B)).cmi_mono
      (image_mono Sum.inl hp) (image_mono Sum.inl (g.leftWing_subset h.width i))
      (truth_disjoint G.left.apart)).trans el
  · have hq : g.outer (i.val + 1) ⊆ G.right.Q :=
      sdiff_subset_sdiff (Subset.refl _) (ball_mono (g.radius_after h.width i))
    exact ((submodular ((Problem.resamples (β := β) g) h.positive) (boxSum ν B)).cmi_mono
      (image_mono Sum.inl (g.rightWing_subset h.width i)) (image_mono Sum.inl hq)
      (truth_disjoint G.right.apart)).trans er

end Setup
end Problem

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Shell
end
