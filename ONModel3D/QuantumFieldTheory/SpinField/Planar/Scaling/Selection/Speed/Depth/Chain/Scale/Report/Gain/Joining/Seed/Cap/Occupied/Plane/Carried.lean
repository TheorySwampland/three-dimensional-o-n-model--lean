module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Plane.Send
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Plane.Occupancy
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Plane.Inactive

/-! The full integral of the occupied rows is supported on the image of exactly their original stations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Plane

open Network Network.Flow Spherical
open Letter.Period.Magnetic (N)
open Letter.Period.Magnetic.Initial (Tested Separate)
open Letter.Period.Magnetic.Initial.Place (blank stack_mem)
open Letter.Period.Magnetic.Placement (Layout inside_place)
open Mixed (Graph)
open Slot (Mass Local point scale)
open Pressure.Convolution (Carried)
open Finset
open QFTInfra.Foundation (Point)
open Recovery.Layer.Match
open scoped Classical

variable {κ : Type} {F G : Frame κ} {o : F.Tables} {l : Grade.Gain F o}
    {b u : ℝ} {M : Projection.Registration.Model F} {θ : Wide}
    {k n N₀ : ℕ} {V X : Finset Site}

open Letter.Period.Magnetic.Recovery.Seed (product_normal)

namespace Priced

theorem carried (h : Priced l θ G b M) (hn : 0 < n)
    (L : Layout G u b k) (i : Fin k → Site)
    (hp : ∀ a, L.center a = Stair.point N₀ (i a))
    (hs : ∀ a, 2*(1/(n:ℝ)) + 7/4*((L.scale a).val*u) ≤ M.radius*(1/(n:ℝ))) (hA : 1 ≤ G.protect) (hu : u < 1/2)
    (Y : Fin k → Mass G u) (hY : ∀ a, i a ∉ X → Y a = point θ (blank G u)) :
    Carried (M.Valid Atlas.Cell.center (1/(n:ℝ)) (X.image (assign hn N₀)))
      (h.send (1/(n:ℝ)) (L.product θ hA hu Y)) := by
  intro T hT
  have ht : Tested (fun v => N.eval _ (h.send (1/(n:ℝ)) v) T) :=
    h.send_test (T := fun x => N.eval _ x T) ⟨T,fun _ => rfl⟩ _
  obtain ⟨t,ht⟩ := ht
  dsimp only at ht
  rw [ht]
  let S := univ.filter fun a => i a ∈ X
  have hh (a) : a ∈ S ↔ i a ∈ X := by simp [S]
  refine inactive (product_normal L θ hA hu t) S θ ?_ Y
    (fun a ha => hY a (fun hx => ha ((hh a).mpr hx)))
  intro x hx
  have hv := h.occupancy (X := X) hn L i hp hs x
    (fun a ha => hx a (fun h => ha ((hh a).mp h)))
  have he := (Carried.raw M (1/(n:ℝ)) hv).smul (amplify l (L.assemble x).val)
  simp only [Function.comp_def,L.product_point]
  rw [← ht,h.send_point]
  exact he T hT

end Priced

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Plane
end
