module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Condition.Rule
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Strip.Index
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Still.Select

/-! Specialize the uniform two-sided test to the actual gate of a record. Its input, all private tests and the signed table are evaluated on one enlarged cylinder. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Condition

open Finset PowerSeries WordJet TreeJet
open scoped Classical

open Critical Reference
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Survey (Index thickness shell district)
open Fold.Density.Still (gate)

variable {A : Type} [Fintype A] [Nonempty A] {m j k g B : ℕ} {K : Channel (width m) A}
    {S : Finset Site} {Q : Model (↥S → A)} {Z : ℝ}
    {p : List Signal.Mark}
local notation "H₀" => thickness 4 j
local notation "Y₀" => shell m g H₀

theorem assigned (h : Rule Q K B j k Z) (hB : Layout.budget m 1 ≤ B)
    (hs : S ⊆ box (Probe.size B j)) (hr : Expense.Record K g j p)
    (hi : Survey.sites K Y₀ p ⊆ S) (i : Index p) (L : Strip H₀) :
    Test Q (gate hi i) ↑(district m g H₀ (p.get i) L.inner)
      (district m g H₀ (p.get i) L.outer : Set Site)ᶜ k Z := by
  refine ⟨h.large,h.order,h.budget,?_,?_⟩
  · intro o
    exact sum_pos (fun a _ => mul_pos (Q.positive a) (UniqueCFT.Report.Law.positive _ o))
      univ_nonempty
  intro I J _ _ U V hu hv
  exact h.strips (Strip.indexed hr i hB hs) ((hr.single i).within.trans hi)
    L U V (Strip.sides L hu hv)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Condition
end
