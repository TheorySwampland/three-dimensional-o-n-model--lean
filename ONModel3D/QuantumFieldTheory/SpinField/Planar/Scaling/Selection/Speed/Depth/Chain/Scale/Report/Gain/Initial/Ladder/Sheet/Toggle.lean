module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Ladder.Sheet.Base

/-! A pair of tables with disjoint sets of active tiles fits into one
table. Every inactive row has empty support. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder.Sheet

open MeasureTheory
open Stress.Fixed.Construction.Mesh.Root
open Recovery.Letter.White (signal)
open scoped Classical

variable {I J E U : Type} {i : Site} (S : Set Site)

def toggle (D : Site → I → Finset Site) (F : Site → J → Finset Site)
    (i : Site) : I ⊕ J → Finset Site :=
  Sum.elim (fun k => if i ∈ S then D i k else ∅) fun k => if i ∈ S then ∅ else F i k

variable {S} {D : Site → I → Finset Site} {F : Site → J → Finset Site}

theorem left_mem {a : I} {x : Site} (h : x ∈ toggle S D F i (.inl a)) :
    i ∈ S ∧ x ∈ D i a := by
  by_cases hi : i ∈ S
  · exact ⟨hi,by simpa [toggle,hi] using h⟩
  · simp [toggle,hi] at h

theorem right_mem {a : J} {x : Site} (h : x ∈ toggle S D F i (.inr a)) :
    i ∉ S ∧ x ∈ F i a := by
  by_cases hi : i ∈ S
  · simp [toggle,hi] at h
  · exact ⟨hi,by simpa [toggle,hi] using h⟩

theorem toggle_apart (hD : Pairwise fun j k => Disjoint (D i j) (D i k))
    (hF : Pairwise fun j k => Disjoint (F i j) (F i k)) :
    Pairwise fun j k => Disjoint (toggle S D F i j) (toggle S D F i k) := by
  rintro (a | a) (b | b) h
  · exact Finset.disjoint_left.mpr fun _ hx hy =>
      Finset.disjoint_left.mp (hD fun he => h (congrArg Sum.inl he)) (left_mem hx).2 (left_mem hy).2
  · exact Finset.disjoint_left.mpr fun _ hx hy => (right_mem hy).1 (left_mem hx).1
  · exact Finset.disjoint_left.mpr fun _ hx hy => (right_mem hx).1 (left_mem hy).1
  · exact Finset.disjoint_left.mpr fun _ hx hy =>
      Finset.disjoint_left.mp (hF fun he => h (congrArg Sum.inr he)) (right_mem hx).2 (right_mem hy).2

theorem toggle_small {d : ℝ} (hD : ∀ a, ∀ x ∈ D i a, ∀ z ∈ D i a, ‖x-z‖ ≤ d)
    (hF : ∀ a, ∀ x ∈ F i a, ∀ z ∈ F i a, ‖x-z‖ ≤ d) :
    ∀ a, ∀ x ∈ toggle S D F i a, ∀ z ∈ toggle S D F i a, ‖x-z‖ ≤ d := by
  rintro (a | a) x hx z hz
  · exact hD a x (left_mem hx).2 z (left_mem hz).2
  · exact hF a x (right_mem hx).2 z (right_mem hz).2

theorem toggle_signal {g : Site → E → I → ℝ} {h : Site → U → J → ℝ}
    (S : Set Site) (D : Site → I → Finset Site) (F : Site → J → Finset Site)
    (w : Site → E × U → I ⊕ J → ℝ) (hl : ∀ i e k, w i e (.inl k) = g i e.1 k)
    (hr : ∀ i e k, w i e (.inr k) = h i e.2 k) :
    (fun i σ e k => signal (toggle S D F i) (w i e) k σ) =
    Draw.together (Draw.muted S fun i σ e k => signal (D i) (g i e) k σ)
      (Draw.muted Sᶜ fun i σ e k => signal (F i) (h i e) k σ) := by
  funext i σ e k
  rcases k with ⟨a | b,j⟩ <;> by_cases hi : i ∈ S <;>
    simp [signal,toggle,Draw.together,Draw.muted,hi,hl,hr]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder.Sheet
end
