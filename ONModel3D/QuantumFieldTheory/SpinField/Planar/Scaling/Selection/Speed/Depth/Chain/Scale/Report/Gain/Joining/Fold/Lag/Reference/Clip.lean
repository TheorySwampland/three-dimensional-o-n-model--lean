module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Reference.Statement
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Reference.Transfer

/-! Clip the insertion at the magnetic site only after moving both raw references. The cutoff and the centered table are shared with the near-hole comparison. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Axial

open Finset PowerSeries WordJet TreeJet Reference
open Chain.Scale.Report.Gain.Carrier.Balance (crop)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open WordJet.Refine (triangle)
open Real (exp)
open scoped Classical

variable {A X : Type} [Fintype A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {m s j k : ℕ} {K : Channel (width m) A} {S : Finset Site}
    {Y : Signal.Mark → ℕ × Finset Site} {p : List Signal.Mark} {v : Site}
    {mark : Fin 2 → A → ℝ} {U : ℤ → Expansion ℕ A X} {δ ε H τ : ℝ}
    {hb : Baseline U s (-(j:ℤ))}
    {V : X → X → (↥(box (j^2)) → A) → Direction} {x y : X}
    {i : Survey.Index p}

def PairCost (mark : Fin 2 → A → ℝ) (u : Direction) (S : Finset Site) (k : ℕ) (H : ℝ) : Prop :=
  ∀ (i : Fin 2) (r t : ↥S) (b : ↥S → A), testNorm k 1 ((point mark u i r * point mark u i t) b) ≤ H

local notation "Q₀" => table hb S x

set_option maxHeartbeats 1000000 in
theorem trim {h : Survey.sites K Y p ⊆ S}
    {hc : StatisticalMechanics.move ((p.get i).1+v) (box (j^2)) ⊆ S}
    {hplus : (p.get i).1 + Survey.axis (p.get i).2.1 ∈ S}
    {hminus : (p.get i).1 - Survey.axis (p.get i).2.1 ∈ S}
    (hr : Reads hb mark V x y i v k ε h hc hplus hminus id)
    (hε : 0 ≤ ε) (he : ε+ε ≤ δ)
    (hp : PairCost mark (reciprocal (Profile.test U s (-(j:ℤ)) (pairTest mark (p.get i).2.1)) x)
      S k H)
    (ht : ∀ O : (↥S → A) → Direction, (∀ b, testNorm k 1 (O b) ≤ H) →
      testNorm k 1 ((Q₀).law (O * Relay.center Q₀ (V x y ∘ crop hc)) -
        (Q₀).law (O * Relay.center Q₀ ((Relay.Truncate.cut k (exp (τ*j)) ∘ V x y) ∘ crop hc))) ≤ ε) :
    Clipped hb mark V x y i v k τ δ h hc hplus hminus := by
  let u := reciprocal (Profile.test U s (-(j:ℤ)) (pairTest mark (p.get i).2.1)) x
  let f := point mark u (p.get i).2.2 (S := S)
  let z : ↥S := ⟨(p.get i).1,h (Survey.included K Y p i (by simp [Survey.support]))⟩
  have move (r : ↥S) (b : Direction)
      (h₀ : testNorm k 1 (b - (Q₀).law (f r * (f z * Relay.center Q₀ (V x y ∘ crop hc)))) ≤ ε) :
      testNorm k 1 (b - (Q₀).law (f r * (f z * Relay.center Q₀
        ((Relay.Truncate.cut k (exp (τ*j)) ∘ V x y) ∘ crop hc)))) ≤ δ := by
    have hv := ht (f r * f z) (hp _ r z)
    rw [mul_assoc (f r) (f z),mul_assoc (f r) (f z)] at hv
    exact (triangle ..).trans ((add_le_add h₀ hv).trans he)
  have hle := (le_add_of_nonneg_right hε).trans he
  exact ⟨⟨hr.1.1.trans hle,move ⟨_,hplus⟩ _ hr.1.2⟩,⟨hr.2.1.trans hle,move ⟨_,hminus⟩ _ hr.2.2⟩⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Axial
end
