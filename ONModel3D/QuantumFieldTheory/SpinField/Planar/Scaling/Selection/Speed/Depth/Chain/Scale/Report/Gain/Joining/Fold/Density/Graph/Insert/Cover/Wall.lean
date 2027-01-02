module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Insert.Cover.Program

/-! The two faces of every actual wall come from the supports
of the original book. This includes all templates in its matrix,
regardless of which basis coefficient is requested. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Insertion.Cover

open Finset Network Diagram Cut
open Flow.Mark (Book)
open Relay.Restore (front_mem rear_mem)
open scoped Classical

variable {κ : Type} [Fintype κ] {s : Shape} {b : Book κ}
    {P : Program (Atom s) (Key s κ)}

theorem inside (b : Book κ) (i : Chain s) (l : ℕ) (a : κ) :
    Printed b (((b.scheme s).wall i l).inside a) := by
  dsimp only [Book.scheme,Cut.scheme]
  apply Printed.combine
  intro w
  apply Printed.word
  intro v hv
  obtain ⟨k,_,rfl⟩ := Multiset.mem_map.mp hv
  exact front_mem b a w k

theorem outside (b : Book κ) (i : Chain s) (l : ℕ) (a : κ) :
    Printed b (((b.scheme s).wall i l).outside a) := by
  dsimp only [Book.scheme,Cut.scheme]
  apply Printed.combine
  intro w
  apply Printed.word
  intro v hv
  obtain ⟨k,_,rfl⟩ := Multiset.mem_map.mp hv
  exact rear_mem b a w k

theorem pair (b : Book κ) (i : Chain s) (l : ℕ) (a c : κ) :
    Printed b ((((b.scheme s).wall i l).outside a).mul (((b.scheme s).wall i l).inside c)) :=
  (outside b i l a).mul (inside b i l c)

theorem Printed.erase (h : Printed b P) (i : Chain s) (l : ℕ) :
    Printed b (((b.scheme s).wall i l).erase P) := by
  rw [Cut.Wall.erase]
  apply h.sub
  apply Printed.combine
  intro k
  exact (inside b i l k.1).mul ((Printed.gate b _).mul ((outside b i l k.2).mul h).close)

theorem Printed.packet (h : Printed b P) (i : Chain s) (n : ℕ) :
    Printed b (Cut.Wall.packet ((b.scheme s).wall i) P n) := by
  induction n with
  | zero => exact h
  | succ n ih => exact ih.erase i n

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Insertion.Cover
end
