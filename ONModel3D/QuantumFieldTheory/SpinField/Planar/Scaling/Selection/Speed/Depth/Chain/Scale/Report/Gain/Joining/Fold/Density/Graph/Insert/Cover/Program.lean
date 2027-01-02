module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Insert.Cover.Site
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Definition

/-! Track actual printed letters in both the unclosed portion
of a summand and each completed ordinary factor. A matrix key
counts separately and will itself be read on printed letters. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Insertion.Cover

open Finset Network Diagram Cut
open Flow.Mark (Book)
open scoped Classical

variable {κ : Type} [Fintype κ] {s : Shape} {b : Book κ}
    {P Q : Program (Atom s) (Key s κ)} {u v : Multiset (Atom s)}

theorem Known.add (h : Known b u) (g : Known b v) : Known b (u + v) :=
  fun i hi => (Multiset.mem_add.mp hi).elim (h i) (g i)

theorem zero (b : Book κ) (s : Shape) : Known b (0 : Multiset (Atom s)) :=
  fun _ h => (Multiset.notMem_zero _ h).elim

def listed (b : Book κ) : Slot (Atom s) (Key s κ) → Prop
  | .inl w => Known b w
  | .inr _ => True

structure Printed (b : Book κ) (P : Program (Atom s) (Key s κ)) : Prop where
  free : ∀ i, Known b (P.free i)
  done : ∀ i, ∀ z ∈ P.done i, listed b z

namespace Printed

theorem factors (h : Printed b P) (i : P.I) (z) (hz : z ∈ P.factors i) : listed b z := by
  rcases Multiset.mem_cons.mp hz with rfl|h'
  · exact h.free i
  exact h.done i z h'

theorem word (h : Known b u) : Printed b (Program.word u) :=
  ⟨fun _ => h,fun _ _ ht => (Multiset.notMem_zero _ ht).elim⟩

theorem gate (b : Book κ) (u : Key s κ) : Printed b (Program.gate u) := by
  refine ⟨fun _ => zero b _,?_⟩
  intro i z hz
  obtain rfl := Multiset.mem_singleton.mp hz
  exact True.intro

theorem close (h : Printed b P) : Printed b P.close :=
  ⟨fun _ => zero b _,h.factors⟩

theorem sub (h : Printed b P) (g : Printed b Q) : Printed b (P.sub Q) :=
  ⟨Sum.rec h.free g.free,Sum.rec h.done g.done⟩

theorem mul (h : Printed b P) (g : Printed b Q) : Printed b (P.mul Q) :=
  ⟨fun i => (h.free i.1).add (g.free i.2),fun i z hz =>
    (Multiset.mem_add.mp hz).elim (h.done i.1 z) (g.done i.2 z)⟩

variable {ι : Type} [Fintype ι] {U : ι → Program (Atom s) (Key s κ)}

theorem combine (w : ι → ℝ) (h : ∀ i, Printed b (U i)) :
    Printed b (Program.combine w U) :=
  ⟨fun i => (h i.1).free i.2,fun i => (h i.1).done i.2⟩

theorem join (h : ∀ i, Printed b (U i)) : Printed b (Program.join U) := by
  constructor
  · intro y a ha
    obtain ⟨i,_,hi⟩ := Multiset.mem_sum.mp ha
    exact (h i).free (y i) a hi
  intro y z hz
  obtain ⟨i,_,hi⟩ := Multiset.mem_sum.mp hz
  exact (h i).done (y i) z hi

end Printed

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Insertion.Cover
end
