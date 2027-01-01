module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Cost.Branch

/-! Choose the measured image of an isolated graph and the support-preserving assembly of a genuine cluster. -/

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
set_option maxHeartbeats 800000
variable (w : Stage M E U n b ha c D B)

variable {e : ℝ} (he : 1 ≤ e) (L : ℝ)

def dispatch (hu : u ∈ source n b A ha) (x : ↥u → Common E) : Common E :=
  if h : ∃ i : Finset (Cell (n*b)), u = {.inl i} then
    w.aloneOp h.choose (x ⟨.inl h.choose,singleton_subset_iff.mp h.choose_spec.symm.subset⟩)
  else
    assembly w.width w.scale w.positive w.threshold w.room w.S (w.P (w.target u)) hu (w.target u) x

theorem dispatch_single
    (hi : ({.inl i} : Finset (Object (Cell (n*b)))) ∈ source n b A ha)
    (x : ↥({.inl i} : Finset (Object (Cell (n*b)))) → Common E) :
    w.dispatch hi x = w.aloneOp i (x ⟨.inl i,mem_singleton_self _⟩) := by
  have h : ∃ j : Finset (Cell (n*b)), ({.inl i} : Finset (Object (Cell (n*b)))) =
      {.inl j} := ⟨i,rfl⟩
  have hij := Sum.inl.inj (singleton_injective h.choose_spec)
  have he (j : Finset (Cell (n*b))) (hj : Sum.inl j ∈ ({Sum.inl i} : Finset (Object (Cell (n*b)))))
      (hij : i = j) : w.aloneOp j (x ⟨.inl j,hj⟩) =
        w.aloneOp i (x ⟨.inl i,mem_singleton_self _⟩) := by subst j; rfl
  rw [dispatch,dite_eq_left h]
  exact he _ _ hij

theorem dispatch_many (hu : u ∈ source n b A ha) (hl : 1 < u.card) (x : ↥u → Common E) :
    w.dispatch hu x =
      assembly w.width w.scale w.positive w.threshold w.room w.S (w.P (w.target u)) hu
        (w.target u) x := by
  unfold dispatch
  split
  next h =>
    obtain ⟨_,he⟩ := h
    rw [he,card_singleton] at hl
    exact (lt_irrefl _ hl).elim
  rfl

end Stage

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Cost
end
