module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Affine.Rows
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Affine.Grid

/-! A register packet is a valid geometric placement on every containing support. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Affine
open Finset Network Network.Flow Acceleration
open Turn.Draw (carry_cancel input_injective unmap)
open Register (Packet)
open Precision.Raise (Record lookup word lookup_idle lookup_occupied)
open Recovery.Letter.Restart.Symmetry (Group3 site digit site_add)
open Letter.Period.Magnetic.Packing (Grid)
open Letter.Period.Magnetic.Report (zone)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical

open Turn.Draw (Mark Marked transport relabel output)
open Stress.Fixed.Construction.Mesh.Root
open Precision.Lift (marker)

variable {X Y Z : Finset Site} {D E V : Finset (Finset Site)} {g : Group3}
    {m : ℕ} {H : ℝ} {z : Site}
open UniqueCFT.Report (Law)
open Recovery.Letter (Word)

variable {κ A : Type} [Fintype A] {F : Frame κ} {u r δ t : ℝ} {n : ℕ}
    {η : Wide} {β : Group3 →* Equiv.Perm A}
    (s : Cluster.Scheme F u r H δ m n)
    (a : A) {P L : Site → Word A m → Law A}
    (hp : Natural β t P) (hl : Natural β t L)
    (ht : 1/2+δ+u ≤ 1) (hr : r ≤ 1) (hf : ∃ k : ℤ, r = F.period^k)
    {d : Entries A F (r*(1/2+δ)) r} {U : A → Slot.Mass F u}
    (hu : Uniform β η d) (hv : Symmetry.Spatial.Strong β η U)


include s in
theorem fits (p : Packet H D) (h : Register.output m D ⊆ X) :
    Precision.Circuit.Fits m u r δ X D := by
  intro i hi
  obtain ⟨A,hA,hi⟩ := Register.mem_support.mp hi
  obtain ⟨y,hy,he⟩ := s.geometry.stays (p.connected A hA) hi
  exact ⟨y,h (Register.subset_output m hA hy),he⟩

omit [Fintype A] in
include hu hv in
theorem direct (p : Packet H D) (q : Packet H E)
    (hY : X.image (travel g z) = Y) (hD : Turn.Draw.carry (fine m g z) D = E)
    (hX : Register.output m D ⊆ X) (hY' : Register.output m E ⊆ Y)
    (v : Record A p (Precision.Raise.children (zone m t) X D)) :
    Twin η g (r • embed z)
      (Precision.Raise.raw s η p ht (Precision.Raise.child_free (zone m t) X D)
        hr hf hX (Precision.Raise.child_cover _ _ _) d U v)
      (Precision.Raise.raw s η q ht (Precision.Raise.child_free (zone m t) Y E)
        hr hf hY' (Precision.Raise.child_cover _ _ _) d U (transfer p q
          (Precision.Raise.child_free _ _ _) (Precision.Raise.child_free _ _ _) a (β g) hD
          (shifted_children (t := t) hY hD) v)) :=
  raw s p q ht (Precision.Raise.child_free _ _ _) (Precision.Raise.child_free _ _ _) hr hf
    (fits s p hX) (fits s q hY') (Precision.Raise.child_cover _ _ _)
    (Precision.Raise.child_cover _ _ _) a hD (shifted_children hY hD) d hu U hv v

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Affine
end
