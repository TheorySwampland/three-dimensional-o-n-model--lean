module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Still.Support
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Still.Ready
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Pay for the bottom observable on the original support, but charge only the retained exterior readings. The selected observations alone determine the clipped output. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Still

open Finset PowerSeries WordJet TreeJet Critical Reference
open Meet.Reading (project)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Real (exp)
open scoped Classical

variable {A X : Type} [Fintype A] [Nonempty A] {m j k b g : ℕ}
    {K : Channel (width m) A} {w : List Signal.Mark} {mark : Fin 2 → A → ℝ}
    {S V : Finset Site} {H B ε M : ℝ} {F : (↥S → A) → Direction}
local notation "Y" => Survey.shell m g (Survey.thickness 4 j)

variable [NormedAddCommGroup X] [NormedSpace ℝ X]
    {W : ℤ → Reference.Expansion ℕ A X}
    {s : ℕ} {x : X} {hb : Baseline W s (-(j:ℤ))}

set_option maxHeartbeats 1500000 in
theorem Restored.local_test (hr : Restored K Y mark w hb x k b B ε M)
    (hrecord : Expense.Record K g j w) (hS : S ⊆ box ⌈exp (b*(j:ℝ))⌉₊)
    (h : Survey.sites K Y w ⊆ S) (E : Finset (Survey.Index w))
    (hV : V ⊆ S) (hB : 1 ≤ b) (hc : j * Entry.cost 1 j + V.card ≤ j^b)
    (hf : Guard k 1 (↑V) F H) :
    let T := Survey.panel K Y mark w
    let Q := TreeJet.table hb S x
    let G := Profile.test W s (-(j:ℤ)) (S := T.sites)
    testNorm k 1 (Q.law (report (channel h) (values T G x E) * F) -
      Q.law (report (selected h E)
        (fun o => Crop.cut B ε k j E.card (retained mark G x E o)) * F)) ≤
      H * charge B (-M) j E.card := by
  obtain ⟨a,ha,he⟩ := read_local hV hf
  have hp := hr E S hS h (Relay.Layout.read A hV) j (Nat.le_mul_of_pos_left _ hB)
    (local_sensed h hrecord E hV hc) a H hf.nonneg ha
  dsimp only at hp
  rw [he,clipped_selected] at hp
  exact hp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Still
end
