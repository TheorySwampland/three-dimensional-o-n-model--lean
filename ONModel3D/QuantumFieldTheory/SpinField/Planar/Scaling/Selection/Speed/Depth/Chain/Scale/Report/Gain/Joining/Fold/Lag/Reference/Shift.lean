module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Reference.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Reference.Color
import Mathlib.Tactic.Abel

/-! Start with the insertion at zero and the marks at their signed relative positions. Two applications of the same translation estimate compare either choice of anchor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Axial

open Finset PowerSeries WordJet TreeJet Reference
open Chain.Scale.Report.Gain.Carrier.Balance (crop)
open Recovery.Letter (Word)
open WordJet.Refine (triangle)
open scoped Classical

variable {A Ω : Type} {S : Finset Site} {j k : ℕ}
    {z w z' w' : ↥S} {a c : Site} {ε H B : ℝ}
    {mark : Fin 2 → A → ℝ} {u : Direction}

theorem track (mark : Fin 2 → A → ℝ) (u : Direction)
    (i : Fin 2) (hz : a + z.val = w.val) :
    Translate.Tracks a (point mark u i z) (point mark u i w) := by
  intro y
  exact congrArg (Exchange.Lift.read mark u i) (congrArg y hz)

theorem two_step {b f g : Direction}
    (h : testNorm k 1 (b-f) ≤ ε) (h' : testNorm k 1 (b-g) ≤ ε) :
    testNorm k 1 (f-g) ≤ ε+ε := by
  rw [← neg_sub,map_neg_eq_map] at h
  exact (triangle ..).trans (add_le_add h h')

variable [Fintype A] {Q : Model (↥S → A)} {V : Word A (j^2) → Direction}

theorem shift (ht : Transfer Q V k B H ε) (ha : ‖a‖ ≤ B) (hc : ‖c‖ ≤ B)
    (h₀ : StatisticalMechanics.move 0 (box (j^2)) ⊆ S)
    (h₁ : StatisticalMechanics.move a (box (j^2)) ⊆ S)
    (h₂ : StatisticalMechanics.move c (box (j^2)) ⊆ S)
    (hz : z.val - a ∈ S) (hw : w.val - a ∈ S)
    (hz' : c + (z.val - a) = z'.val) (hw' : c + (w.val - a) = w'.val)
    (hF : ∀ r t : ↥S, ∀ y,
      testNorm k 1 ((point mark u 0 r * point mark u 0 t) y) ≤ H) :
    let F := point mark u 0 z * point mark u 0 w
    let G := point mark u 0 z' * point mark u 0 w'
    testNorm k 1 (Q.law F - Q.law G) ≤ ε+ε ∧
    testNorm k 1 (Q.law (F * Relay.center Q (V ∘ crop h₁)) -
      Q.law (G * Relay.center Q (V ∘ crop h₂))) ≤ ε+ε := by
  intro F G
  let r : ↥S := ⟨_,hz⟩
  let t : ↥S := ⟨_,hw⟩
  let Z := point mark u 0 r * point mark u 0 t
  have hs := ht a ha Z F
    ((track (z := r) (w := z) mark u 0 (by change a + (z.val - a) = z.val; abel)).mul
      (track (z := t) (w := w) mark u 0 (by change a + (w.val - a) = w.val; abel))) (hF r t) (hF z w) h₀ h₁
  have hs' := ht c hc Z G
    ((track (z := r) (w := z') mark u 0 hz').mul
      (track (z := t) (w := w') mark u 0 hw')) (hF r t) (hF z' w') h₀ h₂
  exact ⟨two_step hs.1 hs'.1,two_step hs.2 hs'.2⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Axial
end
