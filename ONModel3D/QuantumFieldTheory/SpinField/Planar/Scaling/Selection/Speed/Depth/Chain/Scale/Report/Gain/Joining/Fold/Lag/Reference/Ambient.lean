module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Reference.Normalize
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Local.Ambient
import Mathlib.Tactic.Ring

/-! Express the unshifted pair and its hole simultaneously on the same signed table as the magnetic word. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Axial

open Finset PowerSeries WordJet TreeJet Reference
open Meet.Reading (project)
open Chain.Scale.Report.Gain.Carrier.Balance (crop)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical

variable {A X : Type} [Fintype A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {m j s : ℕ} {S : Finset Site} {K : Channel (width m) A}
    {Y : Signal.Mark → ℕ × Finset Site} {p : List Signal.Mark} {c : Site}
    {mark : Fin 2 → A → ℝ}
    {U : ℤ → Expansion ℕ A X}
    (hb : Baseline U s (-(j:ℤ))) (hc : Consistent U s (-(j:ℤ)))

local notation "G" => Profile.test U s (-(j:ℤ))

include hc in
theorem exposure (h : Survey.sites K Y p ⊆ S)
    (hv : StatisticalMechanics.move c (box (j^2)) ⊆ S)
    (V : X → X → (↥(box (j^2)) → A) → Direction) (x y : X) (i : Survey.Index p)
    (hp : 0 < Profile.base (G (pairTest mark (p.get i).2.1)))
    (h₀ : (0 : Site) ∈ S) (h₁ : Survey.axis (p.get i).2.1 ∈ S) :
    let Q := table hb S x
    let u := reciprocal (G (pairTest mark (p.get i).2.1)) x
    let F := point mark u 0 ⟨0,h₀⟩ * point mark u 0 ⟨_,h₁⟩
    Q.law F = 1 ∧
    Q.law (F * Relay.center Q (V x y ∘ crop hv)) =
      reference (Survey.panel K Y mark p) U s j V x y c i := by
  intro Q u F
  let f := Survey.reference K Y mark p i
  have he (W : (↥S → A) → Direction) :
      Q.law (F * W) = Q.law ((C ∘ (f ∘ project h)) * W) * (u*u) := by
    unfold F
    rw [mul_assoc,raw_pair]
    rfl
  constructor
  · have hz := he 1
    rw [mul_one,mul_one] at hz
    change Q.law F = Q.raw (f ∘ project h) * (u*u) at hz
    rw [hz,← ambient_read hb hc x h,← reference_read p mark K Y hc i]
    exact normalized hc K Y (p.get i) x hp
  rw [he,← ambient_hole hb hc x h hv]
  exact (log_reference hc x y V c i hp).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Axial
end
