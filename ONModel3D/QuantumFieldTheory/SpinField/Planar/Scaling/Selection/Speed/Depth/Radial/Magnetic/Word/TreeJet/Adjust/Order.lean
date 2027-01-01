module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Entry.Context
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Entry.Estimate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Local.Control
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The thick product has the same value in the geometric multiset and the ordered measurement. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Adjust

open Filter Finset Real WordJet PowerSeries
open scoped Classical Topology

variable {k j d : ℕ} {r C₀ δ y H : ℝ} {v : Direction}

open Critical
open Reference (Channel)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Entry (Output sample)
open Signal (Mark)


open Network
open Network.Flow.Mark (Book)
open Contact (Words marks)
open Magnetic.Word.Geometry (Ready)
open Survey (Index)
open Layout (point sensor budget)
open Entry (thin)

variable {A X : Type} [Fintype A] [Nonempty A]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {m N g B : ℕ} {K : Channel (width m) A}
    {R ρ : Spacing} {κ : Type} {F : Flow.Frame κ} {book : Book κ} {t : F.Tone}
    {w : Words t} {ε η D b c : ℝ}
local notation "M₀" => marks book t j w
local notation "W" => box (Survey.extentBox m j)
local notation "Y" => thin m g j
local notation "Z" => sensor m N ρ j

theorem product {C : Type} [CommMonoid C] (book : Book κ) (j : ℕ)
    (hw : Ready ε t j w) (h : Cut.Atom (Contact.form t) → Mark → C) :
    (∏ i : Index (marks book t j w), h (Target.atom w i) ((marks book t j w).get i)) =
      (w.map (fun u => h u (point book t j u))).prod := by
  simp only [Layout.located hw]
  let f := fun u => h u (point book t j u)
  unfold Target.atom
  rw [Fintype.prod_equiv (Target.numbering book j w) _ (fun i => f (w.toList.get i)) (fun _ => rfl)]
  rw [← List.prod_ofFn,← Function.comp_def,← List.map_ofFn,List.ofFn_get]
  rw [← Multiset.prod_coe,← Multiset.map_coe,Multiset.coe_toList]

variable {Q : Model (↥W → A)} (h : Entry.Context K N R ρ book t j ε) (hw : Ready ε t j w)

omit [Nonempty A] in
include h hw in
theorem separate :
    Pairwise fun i l : Index M₀ =>
      Disjoint (↑(Layout.field m N ρ j (List.get M₀ i)) : Set Site)
        (↑(Layout.field m N ρ j (List.get M₀ l)) : Set Site) :=
  fun _ _ hne => Set.disjoint_left.mpr fun _ hx hy =>
    disjoint_left.mp (h.schedule.separate hw h.spread h.short hne) hx hy

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Adjust
end
