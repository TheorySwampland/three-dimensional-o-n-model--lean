module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Cost.Assembly
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Geometry.Seat

/-! True readings retain the original graph items at the new scale, including overlapping scalar supports. -/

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

private theorem inside {X : Type} {w : Finset (Object X)} (j : ↥w) :
    regionOf j.val ⊆ unionChild w := fun _ hx => mem_biUnion.mpr ⟨j.val,j.property,hx⟩

theorem assembly_read (hs : 2*M.radius ≤ A)
    (had : admitted (blocks (contact (n*b) A ha)) (active (n*b) A ha) u)
    (a : Anchor (n*b)) (hl : 1 < u.card)
    (g : ↥u → Graph) (hg : ∀ j, M.Valid Cell.center (1/((n*b:ℕ):ℝ)) (visible j.val) (g j))
    (x : ↥u → Common E) (hx : ∀ j, Spherical.Projection.Carrier.total (x j) =
      M.raw (1/((n*b:ℕ):ℝ)) (g j)) :
    Spherical.Projection.Carrier.total (assembly hn hb' hb hA hL S P hu (seat a hb u) x) =
      M.raw (1/(n:ℝ)) (pool g) := by
  let : Nonempty ↥u := (mem_filter.mp hu).2.1.to_subtype
  have hy (j : u) : (regionOf j.val).image (Cell.parent hb) ⊆ seat a hb u := by
    rw [seat_large a hb hl]
    intro i hi
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hi
    exact parent_mem _ (inside j hv)
  change Spherical.Projection.Carrier.total (packet M Cell.center (1/(n:ℝ)) (seat a hb u) S P
    (Model.gather hn hb' hb (pieces_connected hu) hA hL (seat a hb u)
      (fun j => Spherical.Projection.Carrier.total (x j)))) = _
  rw [packet_read]
  simp only [hx]
  exact Cost.assemble_raw hn hb' hb (pieces_connected hu) hA hL
    (fun j => visible_subset j.val) (visible_gap hs had) hy g hg

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Cost
end
