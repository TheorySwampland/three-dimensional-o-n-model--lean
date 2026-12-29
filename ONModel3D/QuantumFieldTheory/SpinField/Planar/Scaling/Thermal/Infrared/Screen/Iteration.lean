module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Screen.Join
import Mathlib.Tactic.Linarith

/-! Backward descent through the two wings. The large ratio at
the root is fixed before the lattice spacing, giving an output
precision independent of the row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Screen

open Critical NonGaussian Scaling MeasureTheory Filter QFTInfra.Foundation
open Scaling.Equator.Window Stress.Fixed Stress.Fixed.Construction.Displacement
open Report StatisticalMechanics UniqueCFT.Entropy
open White.Predict (Coord vector)
open Gap.Report (Test)
open scoped Topology

local notation "Ω" => SpinConfiguration 2

variable {β X M ε : ℝ} {ν : ProbabilityMeasure Ω} {Y L R : Ramp.Panel}
    {r : ℕ} {d : Ramp.Rate}

open Ramp (Ready ratio choose_ratio)

def End (ν : ProbabilityMeasure Ω) (d : Ramp.Rate) (r : ℕ) : Prop :=
  ∀ (g : Ramp.Gap 0 r ∅) (N : ℝ), Ready d r g.width N → (r:ℝ) ≤ N^(4*d.p) →
    Both ν (boxSum ν r) (g.screen (N^(16*d.p))) g.P g.Q (d.limit N)

theorem descend (hs : Exchange ν d r) (ht : End ν d r)
    (n : ℕ) (g : Ramp.Gap 0 r ∅) (h : Ready d r g.width (ratio r n)) :
    ∃ Y : Ramp.Panel, Y.Fits g.band (ratio r n ^ (32*d.p)) ∧
      Both ν (boxSum ν r) Y g.P g.Q (d.limit (ratio r n)) := by
  induction n using Nat.strong_induction_on generalizing g with
  | ind n ih =>
    by_cases hr : ratio r n ^ (4*d.p) ≤ r
    · obtain ⟨m,hm,hl,hu⟩ := h.child hr
      have he := h.next g.width_pos hl hu hr
      obtain ⟨L,hL,h₁⟩ := ih m hm g.left (by rw [g.left_width]; exact he)
      obtain ⟨R,hR,h₂⟩ := ih m hm g.right (by rw [g.right_width]; exact he)
      obtain ⟨Y,hy,h₃,h₄⟩ := hs g n h hr L R (Ramp.Panel.relax hL (h.cap hl hu))
        (Ramp.Panel.relax hR (h.cap hl hu))
      have hp := pow_le_pow_right₀ (by linarith [h.two] : 1 ≤ ratio r n)
        (by omega : d.p ≤ 32*d.p)
      exact ⟨Y,⟨hy.1.trans g.middle_band,(Ramp.Panel.relax hy hp).2⟩,
        combine g h₁ h₂ h₃ h₄ hL.1 hR.1 hy.1 (account (g := g) h hl)⟩
    exact ⟨_,g.screen_fits h,ht g _ h (le_of_not_ge hr)⟩

theorem relax {P Q : Finset Site} {δ : ℝ} (h : Panel.Reads ν X Y P Q δ) (hδ : δ ≤ ε) :
    Panel.Reads ν X Y P Q ε := by
  intro F hf hF
  obtain ⟨q,hq,h⟩ := h F hf hF
  exact ⟨q,hq,fun Z hz hZ => (h Z hz hZ).trans hδ⟩

theorem fixed (d : Ramp.Rate) (hε : 0 < ε) :
    ∃ M > (0 : ℝ), ∀ᶠ r : ℕ in atTop, ∀ ν : ProbabilityMeasure Ω,
      Exchange ν d r → End ν d r → ∀ g : Ramp.Gap 0 r ∅, g.width = 1 →
      ∃ Y : Ramp.Panel, Y.Fits g.band M ∧ Both ν (boxSum ν r) Y g.P g.Q ε := by
  obtain ⟨x,hx,hN⟩ := ((eventually_ge_atTop d.H).and
    ((tendsto_rpow_atTop d.pos).eventually_ge_atTop (1024*d.C^2/ε))).exists
  have h₁ : 1 ≤ x := by linarith [d.two]
  have h₂ : 0 < x := by linarith
  refine ⟨(2*x)^(32*d.p),by positivity,?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop x,
    tendsto_natCast_atTop_atTop.eventually_ge_atTop ((2*x)^d.p)] with r hr hr' ν hs ht g hg
  obtain ⟨n,hl,hu⟩ := choose_ratio h₂ hr
  have hn := h₂.trans_le hl
  have h : Ready d r g.width (ratio r n) :=
    ⟨hx.trans hl,(pow_le_pow_left₀ hn.le hu.le _).trans hr',by simpa [hg] using h₁.trans hl⟩
  obtain ⟨Y,hy,hY⟩ := descend hs ht n g h
  have hδ : d.limit (ratio r n) ≤ ε := by
    rw [Ramp.Rate.limit,div_le_iff₀ (by positivity),mul_comm ε]
    exact (div_le_iff₀ hε).mp (hN.trans (Real.rpow_le_rpow h₂.le hl d.pos.le))
  exact ⟨Y,Ramp.Panel.relax hy (pow_le_pow_left₀ hn.le hu.le _),
    relax hY.1 hδ,relax hY.2 hδ⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Screen
end
