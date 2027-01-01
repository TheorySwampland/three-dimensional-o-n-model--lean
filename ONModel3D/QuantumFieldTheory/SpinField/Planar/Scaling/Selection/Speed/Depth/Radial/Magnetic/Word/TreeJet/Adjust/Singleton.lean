module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Layout.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Target.Code
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Every admissible template atom occurs in an ordinary singleton at the same depth. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Adjust

open Filter Finset Real WordJet PowerSeries
open scoped Classical Topology

variable {k j d : ℕ} {r C₀ δ y H : ℝ} {v : Direction}

open Network
open Magnetic.Word.Geometry (Ready Allowed unit scene limits diameter)
open Network.Flow.Mark (Book)
open Contact (Words marks)
open Survey (Index)
variable {κ : Type} {F : Flow.Frame κ} {book : Book κ} {t : F.Tone}
    {ε : ℝ} {u : Cut.Atom (Contact.form t)}

theorem singleton (h : Allowed u) (hj : 1 ≤ j)
    (hh : F.period ^ (-(j:ℝ)/3) ≤ unit F.ratio.val (scene t) u) :
    Ready ε t j {u} := by
  refine ⟨⟨?_,by simp,?_⟩,by simpa using hj,?_,?_⟩
  · simpa only [Multiset.mem_singleton,forall_eq] using h
  · simp
  · simpa only [Multiset.mem_singleton,forall_eq] using And.intro hh (limits t u h).2
  exact fun v hv z hz => diameter t v z (by rwa [Multiset.mem_singleton.mp hv])
    (by rwa [Multiset.mem_singleton.mp hz])

theorem exists_index (book : Book κ) (t : F.Tone) (j : ℕ) (u : Cut.Atom (Contact.form t)) :
    ∃ i : Index (marks book t j {u}), Target.atom {u} i = u := by
  have hi : 0 < (marks book t j {u}).length := by rw [Contact.marks_length]; simp
  exact ⟨⟨0,hi⟩,Multiset.mem_singleton.mp (Target.atom_mem _)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Adjust
end
