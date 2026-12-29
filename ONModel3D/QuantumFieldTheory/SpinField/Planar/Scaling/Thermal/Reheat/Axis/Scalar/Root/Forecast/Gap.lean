module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.Step
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Cell.Definition
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Screen.Annulus
import Mathlib.Tactic.Linarith

/-! A fixed subinterval of the radial panel admits the same
prediction scheme. Its required scale is chosen before passing
to small meshes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Forecast

open Critical Filter MeasureTheory StatisticalMechanics PhaseDiagram QFTInfra.Foundation
open Scaling.Equator.Window
open Infrared Infrared.Moving
open NonGaussian
open Planar.Recovery (location)
open scoped Topology

local notation "Ω" => SpinConfiguration 2

open Ramp (Ready ratio choose_ratio)
open Infrared.Screen (Exchange End Both descend relax)

theorem fixed (d : Ramp.Rate) {ε w : ℝ} (hε : 0 < ε) :
    ∃ M > (0 : ℝ), ∀ᶠ r : ℕ in atTop, ∀ ν : ProbabilityMeasure Ω,
      Exchange ν d r → End ν d r → ∀ g : Ramp.Gap 0 r ∅, g.width = w →
      ∃ Y : Ramp.Panel, Y.Fits g.band M ∧ Both ν (boxSum ν r) Y g.P g.Q ε := by
  obtain ⟨x,⟨hx,hw⟩,hN⟩ := (((eventually_ge_atTop d.H).and
    (eventually_ge_atTop ((1/w)^d.p))).and
    ((tendsto_rpow_atTop d.pos).eventually_ge_atTop (1024*d.C^2/ε))).exists
  have h₂ : 0 < x := by linarith [d.two]
  refine ⟨(2*x)^(32*d.p),by positivity,?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop x,
    tendsto_natCast_atTop_atTop.eventually_ge_atTop ((2*x)^d.p)] with r hr hr' ν hs ht g hg
  obtain ⟨n,hl,hu⟩ := choose_ratio h₂ hr
  have hn := h₂.trans_le hl
  have h : Ready d r g.width (ratio r n) :=
    ⟨hx.trans hl,(pow_le_pow_left₀ hn.le hu.le _).trans hr',by rw [hg]; exact hw.trans hl⟩
  obtain ⟨Y,hy,hY⟩ := descend hs ht n g h
  have hδ : d.limit (ratio r n) ≤ ε := by
    rw [Ramp.Rate.limit,div_le_iff₀ (by positivity),mul_comm ε]
    exact (div_le_iff₀ hε).mp (hN.trans (Real.rpow_le_rpow h₂.le hl d.pos.le))
  exact ⟨Y,Ramp.Panel.relax hy (pow_le_pow_left₀ hn.le hu.le _),
    relax hY.1 hδ,relax hY.2 hδ⟩

def layer (a : Spacing) (t : ℝ) := Ramp.ball 0 (Panel.radius a) t

theorem box_layer (a : Spacing) (t : ℝ) :
    layer a t = box ⌊t * (Panel.radius a : ℝ)⌋₊ := Screen.centered _

theorem inner_layer (a : Spacing) : box ⌊a.val⁻¹⌋₊ ⊆ layer a 1 := by
  unfold layer
  rw [Screen.lower]
  apply Critical.Cut.box_subset
  have h := Nat.floor_le_ceil a.val⁻¹
  unfold Panel.radius
  omega

theorem outer_layer {a : Spacing} (ha : a.val ≤ 1/2) :
    layer a 2 ⊆ box (16 * ⌊a.val⁻¹⌋₊) := by
  have h : (2:ℝ) ≤ a.val⁻¹ := by
    rw [le_inv_comm₀ zero_lt_two a.property]
    exact ha.trans_eq (one_div _)
  have hc : ⌈a.val⁻¹⌉₊ ≤ ⌊a.val⁻¹⌋₊ + 1 :=
    Nat.ceil_le.mpr (by push_cast; exact (Nat.lt_floor_add_one _).le)
  have hl : 2 ≤ ⌊a.val⁻¹⌋₊ := Nat.le_floor (by simpa using h)
  unfold layer
  rw [Screen.upper]
  apply Critical.Cut.box_subset
  unfold Panel.radius
  omega

variable {μ : ℕ → ProbabilityMeasure Ω} {a : ℕ → Spacing} {t u ε : ℝ}

theorem fits (h : Panel.Step μ a) (ha : Vanishing a) (R : ℕ → ℕ)
    (ht : 1 ≤ t) (ht' : t < u) (hu : u ≤ 2) (hε : 0 < ε) :
    ∃ M > (0 : ℝ), ∀ᶠ k in atTop, ∃ Y : Ramp.Panel,
      Y.Fits (layer (a k) u \ layer (a k) t) M ∧
      Panel.Reads (μ k) (Panel.mass (μ k) (a k)) Y (layer (a k) t) (Panel.outer a R k) ε := by
  obtain ⟨d,hd⟩ := h
  obtain ⟨M,hM,hf⟩ := fixed (w := u-t) d hε
  refine ⟨M,hM,?_⟩
  have hr := Screen.grow (NonGaussian.Ratio.tendsto_atBot_of_vanishing ha)
  filter_upwards [hd,hr.eventually hf,Tendsto.eventually_le_const (show (0:ℝ) < 1/2 by norm_num) ha]
    with k hk hm hsmall
  let g : Ramp.Gap 0 (Panel.radius (a k)) ∅ :=
    ⟨t,u,ht,ht',hu,layer (a k) t,Panel.outer a R k,Finset.Subset.refl _,
      Finset.sdiff_disjoint.mono_right ((Ramp.ball_mono hu).trans (outer_layer hsmall)),
      Finset.disjoint_empty_right _,Finset.disjoint_empty_right _⟩
  obtain ⟨Y,hy,hb⟩ := hm (μ k) hk.1 hk.2 g rfl
  exact ⟨Y,hy,hb.1⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Forecast
end
