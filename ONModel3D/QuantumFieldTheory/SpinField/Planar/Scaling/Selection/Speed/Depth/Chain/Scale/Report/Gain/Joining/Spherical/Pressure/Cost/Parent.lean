module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Cost.Coherent

/-! Compatible singleton inputs suffice for compatibility of a whole first-stage cluster. -/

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

open Spherical.Projection.Carrier
open Real (exp)
open Acceleration.Scalar

variable {E U : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    {c D B : ℝ} {i : Finset (Cell (n*b))}

namespace Stage
variable (w : Stage M E U n b ha c D B)

variable (A₀ : Finset (Cell n) → Submodule ℝ (Common E))

theorem parent (h : w.Packets A₀) (hu : u ∈ source n b A ha)
    (z : ↥u → Common E)
    (hd : ∀ (j : Cell (n*b)) (hj : .inl {j} ∈ u),
      w.point j (z ⟨.inl {j},hj⟩) ∈ A₀ {Cell.parent w.positive j}) :
    w.dispatch hu z ∈ A₀ (w.target u) := by
  by_cases he : ∃ i : Finset (Cell (n*b)), u = {.inl i}
  · obtain ⟨i,rfl⟩ := he
    rw [w.dispatch_single]
    have hi : (contact (n*b) A ha).Connected i :=
      pieces_connected hu ⟨.inl i,mem_singleton_self _⟩
    by_cases hc : i.card = 1
    · obtain ⟨j,rfl⟩ := card_eq_one.mp hc
      rw [w.point_eq,target,one_route]
      exact hd j _
    exact w.multi A₀ h hi hc _
  rw [dispatch,dite_eq_right he]
  exact w.grouped A₀ h hu z

end Stage

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Cost
end
