module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Reference.Shift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Reference.Symmetric

/-! Compare both readings when the displaced locations have the prescribed differences from the insertion site. The original pair uses color zero and the destination pair uses the magnetic color. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Axial

open Finset PowerSeries WordJet TreeJet Reference
open Chain.Scale.Report.Gain.Carrier.Balance (crop)
open Expense (Same Marked Invariant action)
open Recovery.Letter (Word)
open Recovery.Letter.Restart.Symmetry (Group3)
open scoped Classical

variable {A : Type} [Fintype A] {S : Finset Site} {j k : ℕ}
    {z w z' w' : ↥S} {a c : Site} {ε H B : ℝ}
    {mark : Fin 2 → A → ℝ} {u : Direction} {β : Group3 →* Equiv.Perm A}
    {Q : Model (↥S → A)} {V : Word A (j^2) → Direction}

theorem paired (ht : Transfer Q V k B H ε) (ha : ‖a‖ ≤ B) (hc : ‖c‖ ≤ B)
    (h₀ : StatisticalMechanics.move 0 (box (j^2)) ⊆ S)
    (h₁ : StatisticalMechanics.move a (box (j^2)) ⊆ S)
    (h₂ : StatisticalMechanics.move c (box (j^2)) ⊆ S)
    (hz : z.val - a ∈ S) (hw : w.val - a ∈ S)
    (hz' : c + (z.val - a) = z'.val) (hw' : c + (w.val - a) = w'.val)
    (hF : ∀ r t : ↥S, ∀ y,
      testNorm k 1 ((point mark u 0 r * point mark u 0 t) y) ≤ H)
    (hm : Marked β mark)
    (hQ : ∀ g : Group3, g.1 = 1 → Invariant Q k (action β S g))
    (hV : Fixed β k V) (i : Fin 2) :
    let F := point mark u 0 z * point mark u 0 w
    let G := point mark u i z' * point mark u i w'
    testNorm k 1 (Q.law F - Q.law G) ≤ ε+ε ∧
    testNorm k 1 (Q.law (F * Relay.center Q (V ∘ crop h₁)) -
      Q.law (G * Relay.center Q (V ∘ crop h₂))) ≤ ε+ε := by
  intro F G
  have he := shift ht ha hc h₀ h₁ h₂ hz hw hz' hw' hF
  have hu := recolor hm hQ u i z' w' (V := 1) (fun _ _ _ => rfl)
  rw [mul_one,mul_one] at hu
  have hv := recolor hm hQ u i z' w'
    (center_swap Q (e := action β S (Exchange.Axis.swap i)) (V := V ∘ crop h₂)
      (fun y => hV (Exchange.Axis.swap i) rfl (crop h₂ y)))
  rw [← mul_assoc,← mul_assoc] at hv
  unfold G
  rw [same_error hu,same_error hv]
  exact he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Axial
end
