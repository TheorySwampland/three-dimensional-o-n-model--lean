module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Paired.Leg
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Still.Visible

/-! Use only the retained observations in the first joint price. Their original support may overlap the deleted leg. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Paired

open Finset Reference TreeJet WordJet
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Relay.Layout (Placed domain)
open Meet.Erase (inputs)
open scoped Classical

variable {A : Type} [Fintype A] [Nonempty A] {m c j d R N B k g : ℕ} {z p : Site}
    {K : Channel (width m) A} {r δ η : ℝ}
    {w : List Signal.Mark} {Q : Model (↥(domain m (c*j)) → A)}
    (h : Placed m N (c*j) R z) (hc : Meet.Mixing.Interior K)

local notation "Y₀" => Survey.shell m g (Survey.thickness 4 j)
local notation "D" => (TreeJet.Layout.outer m ((c*j)^N) R z : Set Site)

theorem paired_marker (hB : TreeJet.Layout.budget m N ≤ B)
    (hs : StableLaw K B (2*c*j) k r δ η Q)
    (hc' : 1 ≤ c) (hr : Expense.Record K g j w)
    (ht : Survey.sites K Y₀ w ⊆ domain m (c*j))
    (E : Finset (Survey.Index w))
    (hl : ∀ i ∈ E, (↑(inputs K ((Y₀) (w.get i)).2 ((Y₀) (w.get i)).1) : Set Site) ⊆ Dᶜ) :
    Q.Faithful ((Still.selected ht E).join (h.sample hc)) k r δ η := by
  have hn := Nat.le_mul_of_pos_left j (by omega : 0 < 2*c)
  have hj := hr.large.trans hn
  have hv : Entry.cost N j ≤ Entry.cost N (2*c*j) := Nat.pow_le_pow_left hn _
  exact join hB hj hs
    (promote (Still.selected_bundle ht hr E hl h.exponent) hn (Nat.mul_le_mul hn hv))
    (inner h hc) disjoint_compl_left

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Paired
end
