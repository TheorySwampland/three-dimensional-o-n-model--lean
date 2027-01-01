module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Contact.Parcel

/-! Recover a concrete shifted chart for each active annulus,
with the marked and the exterior reports on opposite sides. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Contact

open Network Network.Diagram Reference
open Network.Flow.Mark (Book)
open Magnetic.Word.Geometry (Ready scene)
open Survey (extentBox thickness shell Admissible Isolated Index)
open Seed (Stencil)
open Magnetic.Word.Cross (Place)
open Recovery.Layer.Band.Tree (extent)
open Selection.Return.Local.Digit.Hole (ancestor)
open QFTInfra.Foundation (radius)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Filter Finset
open scoped Classical Topology

variable {κ : Type} {F : Flow.Frame κ} {A : Type} [Fintype A]
    {b : Book κ} {t : F.Tone} {m g j k : ℕ} {K : Channel (width m) A}
    {ε : ℝ}

variable {w : List Signal.Mark}

theorem Parcel.placement (h : Parcel m g k j K w)
    (hc : Meet.Mixing.Interior K) (hb : 1 < width m) (hg : 0 < g) (i : Index w) :
    let L := thickness 4 j
    let n := Survey.stop m g L (w.get i).2.1
    ∃ N ≥ L, ∃ P : Place (6*extentBox m j) L N (extent m n),
      P.z = width (extent m n) • ancestor m (n+1) (w.get i).1 ∧
        Isolated K (shell m g L) w i P :=
  Survey.isolate hc hb hg h.gaps.2.1 (fun i => (h.gaps.2.2.2 i).1) h.gaps.2.2.1 h.inside le_rfl i

theorem Parcel.remote (h : Parcel m g k j K w)
    (hc : Meet.Mixing.Interior K) (hb : 1 < width m) (hg : 0 < g)
    (i a : Index w) (ha : a ≠ i) :
    Disjoint (Meet.Erase.inputs K ((shell m g (thickness 4 j) (w.get i)).2)
        ((shell m g (thickness 4 j) (w.get i)).1))
      (Meet.Erase.inputs K ((shell m g (thickness 4 j) (w.get a)).2)
        ((shell m g (thickness 4 j) (w.get a)).1)) := by
  refine disjoint_left.mpr fun x hx hy => ?_
  have h₁ := Survey.input_distance hc hg h.gaps.2.1 (h.gaps.2.2.2 i).1 hx hb
  have h₂ := Survey.input_distance hc hg h.gaps.2.1 (h.gaps.2.2.2 a).1 hy hb
  rw [norm_sub_rev x _] at h₁
  have h₃ := mul_le_mul_of_nonneg_left
    (norm_sub_le_norm_sub_add_norm_sub (w.get i).1 x (w.get a).1) (Nat.cast_nonneg (α := ℝ) g)
  linarith only [h₁,h₂,h₃,h.gaps.2.2.1 i a ha.symm,Nat.cast_nonneg (α := ℝ) (w.get i).2.1,
    Nat.cast_nonneg (α := ℝ) (w.get a).2.1]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Contact
end
