module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Cost.Visible
import Mathlib.Tactic.Linarith

/-! The admitted labels are separated at the physical protection radius, without imposing disjointness on scalar atoms. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Cost


open Reference Atlas Pressure.Geometry Finset Translation.Vacuum
open Spherical.Projection.Registration
open Network Network.Flow
open Mixed (Graph)
open Letter.Period.Magnetic (N)
open scoped Classical

variable {κ : Type} {F : Frame κ} {M : Model F} {n b : ℕ}
    {A : ℝ} {ha : 0 ≤ A} {u : Finset (Object (Cell (n*b)))}

theorem visible_gap (hA : 2*M.radius ≤ A)
    (h : admitted (blocks (contact (n*b) A ha)) (active (n*b) A ha) u) :
    M.Apart Cell.center (1/((n*b:ℕ):ℝ)) (fun i : u => visible i.val) := by
  intro i j he x hx y hy
  have h' := visible_apart h i.property j.property (fun e => he (Subtype.ext e)) x hx y hy
  have ht : A / ((n*b:ℕ):ℝ) < dist x.center y.center := lt_of_not_ge h'
  rw [← mul_assoc,← mul_div_assoc,mul_one]
  exact lt_of_le_of_lt (div_le_div_of_nonneg_right hA (Nat.cast_nonneg _)) ht

theorem enlarged {X : Type} {p : X → Atlas.Space} {s : ℝ} {i j : Finset X} {g : Graph}
    (h : M.Valid p s i g) (he : i ⊆ j) : M.Valid p s j g := by
  refine ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,fun k => ?_⟩
  obtain ⟨x,hx,hd⟩ := h.2.2.2.2 k
  exact ⟨x,he hx,hd⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Cost
end
