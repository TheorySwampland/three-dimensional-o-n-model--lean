module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Actual.Trial.Choice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Convolution.Order

/-! The chosen chart depends on the physical inventory of the graph alone.
An enumeration cannot decide which pole wins. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Aperture.Polar

open Spherical
open Spherical.Atlas (Space)
open Spherical.Mixed (Graph)
open Spherical.Mixed.Graph
open MeasureTheory Finset
open scoped Classical

variable {D B R : ℝ} {z : Space} {g u : Graph}
    {i j : Fin g.word.1}


open Pressure.Convolution (inventory reorder_of_inventory)

theorem axis_inventory (hD : 2 ≤ D) (hB : 1 ≤ B) (hp : u.Protected D B)
    (z : Space) (he : inventory g = inventory u) : axis D B z g = axis D B z u := by
  obtain ⟨e,hw⟩ := reorder_of_inventory he
  have he₁ : ∀ i, g.word.2 i = u.word.2 (e i) := fun i => congrArg Prod.fst (hw i)
  have he₂ : ∀ i, g.pole i = u.pole (e i) := fun i => congrArg Prod.snd (hw i)
  have he₃ (i) : g.point i = u.point (e i) := by rw [Graph.point,Graph.point,he₁,he₂]
  have he₄ (i) : g.finalScale B i = u.finalScale B (e i) := by rw [finalScale,finalScale,he₁]
  by_cases hc : g.Clearance (D/2) B z
  · have hu : u.Clearance (D/2) B z := by
      intro j
      obtain ⟨i,rfl⟩ := e.surjective j
      rw [← he₄,← he₃]
      exact hc i
    rw [axis_of_clear hc,axis_of_clear hu]
  have hu : ¬u.Clearance (D/2) B z := by
    intro h
    apply hc
    intro i
    rw [he₄,he₃]
    exact h (e i)
  obtain ⟨i,hi,he'⟩ := axis_of_blocked hc
  obtain ⟨j,hj,he''⟩ := axis_of_blocked hu
  have hb (a) : Blocked D B z g a ↔ Blocked D B z u (e a) := by
    rw [Blocked,Blocked,he₃,he₄]
  have h : Leading D B z u (e i) := by
    refine ⟨(hb i).mp hi.1,?_⟩
    intro b
    obtain ⟨a,rfl⟩ := e.surjective b
    rw [← hb,← he₄,← he₄]
    exact hi.2 a
  rw [he',he'',← h.unique hD hB hp hj,candidate,dite_eq_left i.isLt,
    candidate,dite_eq_left (e i).isLt]
  exact congrArg Neg.neg (congrArg₂ displaced (he₃ i) (congrArg (D * ·) (he₄ i)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Aperture.Polar
end
