module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Still.Visible
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Layout.Reveal
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A local test is a deterministic bottom observation. It may overlap every input of the retained exterior experiment. -/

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

theorem read_local (hV : V ⊆ S) (h : Guard k 1 (↑V) F H) :
    ∃ a : (↥V → A) → Direction,
      (∀ y, testNorm k 1 (a y) ≤ H) ∧ report (Relay.Layout.read A hV) a = F := by
  obtain ⟨u⟩ := (inferInstance : Nonempty A)
  let extend (y : ↥V → A) (i : ↥S) := if e : i.val ∈ V then y ⟨i.val,e⟩ else u
  refine ⟨F ∘ extend,fun _ => h.bound _,?_⟩
  rw [Relay.Layout.read,Kernel.report_reveal]
  funext y
  apply h.region
  intro i hi
  simp only [extend,dite_eq_left (show i.val ∈ V from hi),project]
  rfl

theorem local_sensed (h : Survey.sites K Y w ⊆ S) (hr : Expense.Record K g j w)
    (E : Finset (Survey.Index w)) (hV : V ⊆ S)
    (hb : j * Entry.cost 1 j + V.card ≤ j^b) :
    Survey.Sensed K (j^b) j ((selected h E).join (Relay.Layout.read A hV)).prob := by
  have ha := (selected_bundle (U := ∅) h hr E
    (fun _ _ _ _ h₀ => h₀) le_rfl).sensed
  exact ha.attach hV (Kernel.reveal (id : (↥V → A) → _)).privateLaw hb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Still
end
