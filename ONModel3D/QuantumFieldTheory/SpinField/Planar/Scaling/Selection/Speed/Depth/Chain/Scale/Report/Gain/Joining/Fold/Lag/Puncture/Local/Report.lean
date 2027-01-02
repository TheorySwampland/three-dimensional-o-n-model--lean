module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Local.Ambient

/-! The law of the full private report reproduces the word and its outer response on the original terminal rings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture

open Finset PowerSeries WordJet TreeJet Reference
open Meet.Reading (project)
open Chain.Scale.Report.Gain.Carrier.Balance (crop)
open Fold.Density (hole)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical

variable {A X : Type} [Fintype A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {m j s : ℕ} {K : Channel (width m) A} {Y : Signal.Mark → ℕ × Finset Site}
    {w : List Signal.Mark} {S : Finset Site} {c : Site}
    {U : ℤ → Reference.Expansion ℕ A X}
    (hb : Baseline U s (-(j:ℤ))) (hc : Consistent U s (-(j:ℤ)))
    (x : X)

local notation "Q₀" => TreeJet.table hb S x
local notation "G₀" => Profile.test U s (-(j:ℤ))

variable (h : Survey.sites K Y w ⊆ S)
    (hv : StatisticalMechanics.move c (box (j^2)) ⊆ S)
    (V : X → X → (↥(box (j^2)) → A) → Direction) (y : X)

include hc in
theorem report_hole (f : Survey.Record Y w A → Direction) :
    (∑ o, hole U s j V x y c (Survey.joint K Y w o) * f o) =
      (Q₀).law (report (Density.Still.channel h) f * Relay.center Q₀ (V x y ∘ crop hv)) := by
  rw [weighted_report]
  exact sum_congr rfl fun o _ =>
    congrArg (· * f o) (ambient_hole hb hc x h hv V y (Survey.joint K Y w o))

include hc in
theorem report_word (f : Survey.Record Y w A → Direction) :
    (∑ o, G₀ (Survey.joint K Y w o) x * f o) =
      (Q₀).law (report (Density.Still.channel h) f) := by
  rw [Model.measured]
  refine sum_congr rfl fun o _ => congrArg (· * f o) ?_
  rw [Model.charge,Model.tilt,Model.payment _ (fun a => (Density.Still.channel h).nonneg a o)]
  exact ambient_read hb hc x h (Survey.joint K Y w o)

variable (mark : Fin 2 → A → ℝ)
local notation "T₀" => Survey.panel K Y mark w

include hc in
theorem ambient_series :
    (T₀).series G₀ x = (Q₀).law (report (Density.Still.channel h)
      (fun o => ∏ i ∈ (T₀).legs, (T₀).leg G₀ o i x)) :=
  report_word hb hc x h _

include hc in
theorem ambient_joint :
    (∑ o ∈ (T₀).atoms, hole U s j V x y c ((T₀).joint o) *
      ∏ i ∈ (T₀).legs, (T₀).leg G₀ o i x) =
      (Q₀).law (report (Density.Still.channel h)
        (fun o => ∏ i ∈ (T₀).legs, (T₀).leg G₀ o i x) * Relay.center Q₀ (V x y ∘ crop hv)) :=
  report_hole hb hc x h hv V y _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture
end
