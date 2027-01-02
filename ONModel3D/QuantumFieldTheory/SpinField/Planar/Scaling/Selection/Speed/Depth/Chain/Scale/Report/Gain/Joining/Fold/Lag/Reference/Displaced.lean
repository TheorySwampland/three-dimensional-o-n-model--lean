module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Reference.Ambient
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Reference.Paired

/-! Use the signed offset of the insertion to relocate an actual two-site reference, keeping its original denominator. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Axial

open Finset PowerSeries WordJet TreeJet Reference
open Chain.Scale.Report.Gain.Carrier.Balance (crop)
open Expense (Marked Invariant action)
open Recovery.Letter.Restart.Symmetry (Group3)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical

variable {A X : Type} [Fintype A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {m s j k : ℕ} {S : Finset Site} {K : Channel (width m) A}
    {Y : Signal.Mark → ℕ × Finset Site} {p : List Signal.Mark} {a c : Site}
    {mark : Fin 2 → A → ℝ} {β : Group3 →* Equiv.Perm A}
    {U : ℤ → Expansion ℕ A X} {δ ε H B : ℝ}
    (hb : Baseline U s (-(j:ℤ))) (hc : Consistent U s (-(j:ℤ)))
    (V : X → X → (↥(box (j^2)) → A) → Direction) (x y : X)
    (i : Survey.Index p)

local notation "D₀" => Survey.axis (Prod.fst (Prod.snd (List.get p i)))
local notation "G₀" => Profile.test U s (-(j:ℤ)) (pairTest mark (Prod.fst (Prod.snd (List.get p i))))
local notation "u₀" => reciprocal G₀ x
local notation "Q₀" => table hb S x

include hc in
set_option maxHeartbeats 1000000 in
theorem displaced (h : Survey.sites K Y p ⊆ S)
    (ht : Transfer Q₀ (V x y) k B H ε) (he : ε+ε ≤ δ)
    (ha : ‖a‖ ≤ B) (h' : ‖c‖ ≤ B)
    (h₀ : StatisticalMechanics.move 0 (box (j^2)) ⊆ S)
    (h₁ : StatisticalMechanics.move a (box (j^2)) ⊆ S)
    (h₂ : StatisticalMechanics.move c (box (j^2)) ⊆ S)
    (hz : 0-a ∈ S) (hw : D₀-a ∈ S) (z w : ↥S)
    (hz' : c + (0-a) = z.val) (hw' : c + (D₀-a) = w.val)
    (hp : 0 < Profile.base G₀)
    (hF : ∀ r t : ↥S, ∀ b,
      testNorm k 1 ((point mark u₀ 0 r * point mark u₀ 0 t) b) ≤ H)
    (hm : Marked β mark)
    (hQ : ∀ g : Group3, g.1 = 1 → Invariant Q₀ k (action β S g))
    (hV : Fixed β k (V x y)) :
    let f := point mark u₀ (p.get i).2.2
    let W := Relay.center Q₀ (V x y ∘ crop h₂)
    testNorm k 1 (1 - (Q₀).law (f z * f w)) ≤ δ ∧
    testNorm k 1 (reference (Survey.panel K Y mark p) U s j V x y a i -
      (Q₀).law (f z * (f w * W))) ≤ δ := by
  intro f W
  have hzs : (0 : Site) ∈ S := h (Survey.included K Y p i (by simp [Survey.support]))
  have hws : D₀ ∈ S := h (Survey.included K Y p i (by simp [Survey.support]))
  obtain ⟨ho,hu⟩ := exposure hb hc h h₁ V x y i hp hzs hws
  obtain ⟨hr,hv⟩ := paired (z := ⟨0,hzs⟩) (w := ⟨D₀,hws⟩) (z' := z) (w' := w)
    ht ha h' h₀ h₁ h₂ hz hw hz' hw' hF hm hQ hV (p.get i).2.2
  rw [ho] at hr
  rw [hu,mul_assoc] at hv
  exact ⟨hr.trans he,hv.trans he⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Axial
end
