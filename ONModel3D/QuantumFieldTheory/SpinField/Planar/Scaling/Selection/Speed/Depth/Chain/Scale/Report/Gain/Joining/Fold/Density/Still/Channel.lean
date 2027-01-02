module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Expense.Record
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Weak.Passage

/-! The entire exterior reading depends only on the input cells of the reports. Its ambient set can be enlarged independently of the chosen sites. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Still

open Finset PowerSeries WordJet TreeJet Critical Reference
open Meet.Reading (project)
open Meet.Erase (inputs)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Real (exp)
open scoped Classical

variable {A X : Type} [Fintype A] {m j k g N : ℕ} {K : Channel (width m) A}
    {Y : Signal.Mark → ℕ × Finset Site} {mark : Fin 2 → A → ℝ}
    {w : List Signal.Mark} {S : Finset Site} {U : Set Site}
    {B r ε δ : ℝ}

def channel (h : Survey.sites K Y w ⊆ S) :
    Kernel (↥S → A) (Survey.Record Y w A) where
  prob x o := Survey.joint K Y w o (project h x)
  nonneg _ _ := (Survey.joint_pos ..).le
  total _ := Survey.joint_sum ..

theorem located (h : Survey.sites K Y w ⊆ S)
    (hl : ∀ i : Survey.Index w, (↑(inputs K (Y (w.get i)).2 (Y (w.get i)).1) : Set Site) ⊆ Uᶜ) :
    Located (channel h) Uᶜ := by
  intro x y e
  funext o
  change Survey.joint K Y w o (project h x) = Survey.joint K Y w o (project h y)
  refine prod_congr rfl fun i _ => ?_
  unfold Survey.margin Survey.draw
  refine congrArg (fun v => (Meet.Erase.rows K (Y (w.get i)).2
    (Y (w.get i)).1 v).mass (o i)) ?_
  exact funext fun z => e _ (hl i z.property)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Still
end
