module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Geometry.Route
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Carrier.Assign

/-! The prescribed registration of a lone graph is a valid physical placement, with either a full image or a chosen parent. -/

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

variable {E U : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    (hn : 0 < n) (hb' : 4 ≤ b) (hb : 0 < b) (hA : 16 ≤ A) (hL : A ≤ 3*M.radius)
    (S : U →L[ℝ] E) (P : N Graph →L[ℝ] U) (hu : u ∈ source n b A ha)
    (y : Finset (Cell n))

variable {i : Finset (Cell (n*b))} (a : Anchor (n*b))

private theorem image_output {X Y : Type} (p : X → Y) (t : Finset X) :
    output p ({.inl t} : Finset (Object X)) = t.image p := by
  rw [output,singleton_biUnion]
  rfl


theorem alone_route (i : Finset (Cell (n*b))) :
    Route hb i (seat a hb {.inl i}) := by
  rcases seat_move a hb {.inl i} with h|⟨j,x,he,hx,hc,hs⟩
  · refine Or.inl (h.trans ((image_output _ _).trans ?_))
    exact congrArg (fun d => @Finset.image (Cell (n*b)) (Cell n) d (Cell.parent hb) i) (Subsingleton.elim _ _)
  have hij := Sum.inl.inj (singleton_injective he)
  subst j
  exact Or.inr ⟨x,hx,hc,hs⟩

theorem one_route (i : Cell (n*b)) :
    seat a hb {.inl {i}} = {Cell.parent hb i} := by
  have hs := (alone_route hb a {i}).inside
  rw [image_singleton] at hs
  have hn : (seat a hb {.inl {i}}).Nonempty := by
    rcases alone_route hb a {i} with h|⟨j,_,_,h⟩
    · rw [h,image_singleton]
      exact singleton_nonempty _
    rw [h]
    exact singleton_nonempty _
  exact eq_of_subset_of_card_le hs (by rw [card_singleton]; exact card_pos.mpr hn)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Cost
end
