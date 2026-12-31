module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey.Slice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cross.Place

/-! A single marked site lies in the inner history. All other
marks and their private reports depend only on the exterior.
No reference pair enters this separation condition. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey

open Finset Reference
open Meet.Erase (inputs rows)
open UniqueCFT.Report (Law)
open Signal (Mark)
open Profile (Panel)
open scoped Classical

variable {A : Type} [Fintype A] {b : ℕ} (K : Channel b A)
    (Y : Signal.Mark → ℕ × Finset Site) (m : Fin 2 → A → ℝ)
    (w : List Signal.Mark)
variable (u : Finset (Index w)) (i : Index w) (f : Record Y w A → ℝ)

local notation "V" => sites K Y w

open Magnetic.Word.Cross (Place Full Inner Outer raw)
open Recovery.Layer.Band.Tree (combine)
open Meet.Reading (project)
variable {D L N R₀ : ℕ} (P : Place D L N R₀)
    (h : sites K Y w ⊆ box (4*D))

structure Isolated : Prop where
  center : (w.get i).1 - P.z ∈ box (combine (L/2) R₀)
  remote : ∀ j, j ≠ i → (w.get j).1 - P.z ∉ box (combine L R₀)
  leaves : ∀ j, j ≠ i → ∀ x ∈ inputs K (Y (w.get j)).2 (Y (w.get j)).1,
    x - P.z ∉ box (combine L R₀)

variable {K Y w i P}

theorem Isolated.inner (H : Isolated K Y w i P) :
    Inner (L/2) (marker K Y m w i ∘ project h ∘ P.view) := by
  intro x y hxy
  exact congrArg (m (w.get i).2.2) (hxy ⟨_,P.covers _ (h (included K Y w i
    (show (w.get i).1 ∈ support K Y (w.get i) by simp [support])))⟩ H.center)

theorem Isolated.outer (H : Isolated K Y w i P)
    (e : Recovery.Letter.Word A L → Output Y w A i) :
    Outer L (fun x : Full A A R₀ L N =>
      trial K Y m w u i f (project h) (e x.1,P.view x)) := by
  intro x y he hxy
  have hv (a : Site) (ha : a ∈ sites K Y w) (hh : a-P.z ∉ box (combine L R₀)) :
      project h (P.view x) ⟨a,ha⟩ = project h (P.view y) ⟨a,ha⟩ :=
    hxy ⟨_,P.covers _ (h ha)⟩ hh
  dsimp only [trial]
  rw [he]
  refine payoff_eq K Y m w u i f _ ?_ ?_
  · intro j hj
    unfold draw
    apply congrArg (rows K _ _)
    exact funext fun a => hv _ _ (H.leaves j hj _ a.property)
  exact fun j hj => congrArg (m (w.get j).2.2) (hv _ _ (H.remote j hj))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey
end
