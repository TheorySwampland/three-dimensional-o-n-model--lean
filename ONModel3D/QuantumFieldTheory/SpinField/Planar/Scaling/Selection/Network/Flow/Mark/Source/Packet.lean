module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Source.Tag
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cut.Point

/-! Every template consists only of new letters. Each packet leaves the number of occurrences of a pre-existing leg unchanged. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Source

open Finset
open Speed.Depth.Radial.Magnetic.Word.Cut (Program Wall)
open Speed.Depth.Radial.Magnetic.Word
open scoped Classical

variable {α β κ : Type} [Fintype κ] {t : α} {P : Program α β} {n : ℕ}
    {s : Diagram.Shape}

theorem Degree.erase (h : Degree t P n) {W : Wall α β κ}
    (hi : ∀ i, Degree t (W.inside i) 0) (ho : ∀ i, Degree t (W.outside i) 0) :
    Degree t (W.erase P) n := by
  rw [Wall.erase]
  refine h.sub (Degree.combine _ fun ij => ?_)
  simpa only [zero_add] using
    (hi ij.1).mul ((Degree.gate t (W.key ij.1 ij.2)).mul ((ho ij.2).mul h).close)

theorem Degree.packet (h : Degree t P n) {W : ℕ → Wall α β κ}
    (hi : ∀ j i, Degree t ((W j).inside i) 0) (ho : ∀ j i, Degree t ((W j).outside i) 0)
    (m : ℕ) : Degree t (Wall.packet W P m) n := by
  induction m with
  | zero => exact h
  | succ m ih => exact ih.erase (hi m) (ho m)

omit [Fintype κ] in
theorem Degree.merge {d : Diagram.Branch s → ℕ} {U : Diagram.Branch s → Program α β}
    {D : Finset (Diagram.Branch s)} (h : ∀ i ∈ D, Degree t (U i) (d i)) :
    Degree t (Cut.Scheme.merge D U) (∑ i ∈ D, d i) := by
  rw [← D.sum_attach d]
  exact Degree.join (P := fun i : D => U i.val) (d := fun i => d i.val) fun i => h i.val i.property

open QFTInfra.Foundation (Point)
open Stress.Insertion.Radial (Word)

theorem absent (q : Diagram.Leg s) (i : Diagram.Chain s) (j : ℕ) (w : Word)
    (z : Fin w.length → Point 2) :
    Degree (.inl q) (Program.word (β := β) (Cut.points i j w z)) 0 := by
  have he : Sum.inl q ∉ Cut.points i j w z := by
    intro h
    obtain ⟨_,_,he⟩ := Multiset.mem_map.mp h
    contradiction
  have ht := Degree.word (β := β) (Sum.inl q) (Cut.points i j w z)
  rw [@Multiset.count_eq_zero_of_notMem _ (fun x y => Classical.propDecidable (x = y)) _ _ he] at ht
  exact ht

variable {a b u v : ℝ} (Δ : ℝ) (c : κ → Eliminate.Label a b →₀ ℝ)
    (d : κ → Eliminate.Label u v →₀ ℝ)

theorem unchanged {q : Diagram.Leg s} {U : Program (Cut.Atom s) (Cut.Key s κ)}
    (h : Degree (.inl q) U n) (i : Diagram.Chain s) (m : ℕ) :
    Degree (.inl q) (Wall.packet ((Cut.scheme Δ c d s).wall i) U m) n := by
  apply h.packet
  · exact fun _ _ => Degree.combine _ fun _ => absent _ _ _ _ _
  exact fun _ _ => Degree.combine _ fun _ => absent _ _ _ _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Source
end
