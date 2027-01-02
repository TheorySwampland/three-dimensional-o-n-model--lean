module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Reference.Statement
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Reference.Displaced
import Mathlib.Tactic.Abel

/-! At the first reference hole the other mark lies to the right. At the second hole it lies to the left. Neither offset is reflected. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Axial

open Finset PowerSeries WordJet TreeJet Reference
open Expense (Marked Invariant action)
open Recovery.Letter.Restart.Symmetry (Group3)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical

variable {A X : Type} [Fintype A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {m s j k N : ℕ} {K : Channel (width m) A}
    {Y : Signal.Mark → ℕ × Finset Site} {p : List Signal.Mark} {v : Site}
    {mark : Fin 2 → A → ℝ} {β : Group3 →* Equiv.Perm A}
    {U : ℤ → Expansion ℕ A X} {δ ε H : ℝ}
    (hb : Baseline U s (-(j:ℤ))) (hc : Consistent U s (-(j:ℤ)))
    (V : X → X → (↥(box (j^2)) → A) → Direction) (x y : X)
    (i : Survey.Index p)

local notation "D₀" => Survey.axis (Prod.fst (Prod.snd (List.get p i)))
local notation "z₀" => Prod.fst (List.get p i)
local notation "G₀" => Profile.test U s (-(j:ℤ)) (pairTest mark (Prod.fst (Prod.snd (List.get p i))))
local notation "u₀" => reciprocal G₀ x
local notation "Q₀" => table hb (box N) x

include hc in
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4096 in
theorem pairing (h : Survey.sites K Y p ⊆ box N)
    (hr : Room N j z₀ (p.get i).2.1 v)
    (ht : Transfer Q₀ (V x y) k N H ε) (he : ε+ε ≤ δ)
    (hp : 0 < Profile.base G₀)
    (hF : ∀ r t : ↥(box N), ∀ b,
      testNorm k 1 ((point mark u₀ 0 r * point mark u₀ 0 t) b) ≤ H)
    (hm : Marked β mark)
    (hQ : ∀ g : Group3, g.1 = 1 → Invariant Q₀ k (action β (box N) g))
    (hV : Fixed β k (V x y)) :
    Reads hb mark V x y i v k δ h hr.target.2 hr.plus hr.minus id := by
  let z : ↥(box N) := ⟨z₀,h (Survey.included K Y p i (by simp [Survey.support]))⟩
  let r : ↥(box N) := ⟨_,hr.plus⟩
  let t : ↥(box N) := ⟨_,hr.minus⟩
  have h₀ := hr.origin
  obtain ⟨ha,hb'⟩ := hr.target
  constructor
  · obtain ⟨hh,h₁,h₂,h₃⟩ := hr.relative (a := v)
      (le_add_of_nonneg_left (Nat.cast_nonneg _))
    have h₄ := displaced hb hc V x y i h ht he hh ha h₀ h₁ hb' h₂ h₃ z r
      (by change z₀+v+(0-v) = z₀; abel)
      (by change z₀+v+(D₀-v) = z₀+D₀; abel) hp hF hm hQ hV
    let f := point mark u₀ (p.get i).2.2 (S := box N)
    let W := Relay.center Q₀ (V x y ∘ Chain.Scale.Report.Gain.Carrier.Balance.crop hb')
    change testNorm k 1 (1 - (Q₀).law (f z * f r)) ≤ δ ∧
      testNorm k 1 (reference (Survey.panel K Y mark p) U s j V x y v i -
        (Q₀).law (f z * (f r * W))) ≤ δ at h₄
    rw [mul_comm (f z) (f r),mul_left_comm (f z) (f r)] at h₄
    exact h₄
  obtain ⟨hh,h₁,h₂,h₃⟩ := hr.relative (a := D₀+v)
    ((norm_add_le ..).trans_eq (by rw [Magnet.norm_axis]))
  exact displaced hb hc V x y i h ht he hh ha h₀ h₁ hb' h₂ h₃ t z
    (by change z₀+v+(0-(D₀+v)) = z₀-D₀; abel)
    (by change z₀+v+(D₀-(D₀+v)) = z₀; abel) hp hF hm hQ hV

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Axial
end
