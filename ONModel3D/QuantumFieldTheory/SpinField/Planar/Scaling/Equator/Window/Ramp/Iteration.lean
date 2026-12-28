module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Average
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Terminal
import Mathlib.Tactic.Linarith

/-! Backward induction from a noisy terminal wall to a single
deterministic panel. Only a parent that splits has to control the
information of its own panel with the original inner wing. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp

open MeasureTheory StatisticalMechanics UniqueCFT.Entropy Finset
open Stress.Fixed.Construction.Displacement.Report

open Critical NonGaussian

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {c : Site}
    {J : Finset Site} {r : ℕ} {d : Rate} {T : Table ν}

/-- One-step data are needed only on nonterminal gaps. The child
panels may have a larger precision exponent than the new panel. -/
def Step (d : Rate) (T : Table ν) (c : Site) (r : ℕ) (J : Finset Site) : Prop :=
  ∀ (g : Gap c r J) (n : ℕ), Ready d r g.width (ratio r n) →
    ratio r n ^ (4 * d.p) ≤ r → ∀ (L R : Panel),
      L.Fits g.left.band (ratio r n ^ (96 * d.p)) →
      R.Fits g.right.band (ratio r n ^ (96 * d.p)) →
      ∃ (Ω : Type) (_ : MeasurableSpace Ω),
        Nonempty (Trial g T L R (ratio r n ^ d.p) (ratio r n ^ d.α) d.C Ω)

theorem Panel.relax {Y : Panel} {U : Finset Site} {m n : ℝ}
    (h : Y.Fits U m) (hle : m ≤ n) : Y.Fits U n :=
  ⟨h.1, fun i hi => ⟨(h.2 i hi).1, (h.2 i hi).2.trans hle⟩⟩

theorem Step.panel (hs : Step d T c r J) (hν : IsFreeBoundaryState betaChi ν)
    (ht : PointBound T r d.C) (n : ℕ) (g : Gap c r J) (h : Ready d r g.width (ratio r n)) :
    ∃ Y : Panel, Y.Fits g.band (ratio r n ^ (32 * d.p)) ∧ g.error T Y ≤ d.limit (ratio r n) ∧
      (ratio r n ^ (4 * d.p) ≤ r → g.fee T Y ≤ d.C * ratio r n ^ d.α) := by
  induction n using Nat.strong_induction_on generalizing g with
  | ind n ih =>
    by_cases hr : ratio r n ^ (4 * d.p) ≤ r
    · obtain ⟨m, hm, hl, hu⟩ := h.child hr
      have he := h.next g.width_pos hl hu hr
      obtain ⟨L, hL, el, _⟩ := ih m hm g.left (by rw [g.left_width]; exact he)
      obtain ⟨R, hR, er, _⟩ := ih m hm g.right (by rw [g.right_width]; exact he)
      obtain ⟨Ω, inst, ⟨t⟩⟩ := hs g n h hr L R (Panel.relax hL (h.cap hl hu))
        (Panel.relax hR (h.cap hl hu))
      obtain ⟨Y, hy, hf, ey⟩ := t.select d.constant (by linarith [h.power]) hL.1 hR.1
      have hp := pow_le_pow_right₀ (by linarith [h.two] : 1 ≤ ratio r n)
        (by omega : d.p ≤ 32 * d.p)
      exact ⟨Y, Panel.relax hy hp,
        ey.trans ((add_le_add (add_le_add el er) le_rfl).trans (h.join hl)), fun _ => hf⟩
    · exact ⟨_, g.screen_fits h, g.terminal T hν ht h (le_of_not_ge hr), fun h' => (hr h').elim⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp
end
