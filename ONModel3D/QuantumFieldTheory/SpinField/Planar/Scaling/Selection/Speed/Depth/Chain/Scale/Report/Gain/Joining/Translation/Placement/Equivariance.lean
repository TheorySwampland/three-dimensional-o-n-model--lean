module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Placement.Zoom
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Placement.Correspond
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Placement.Align

/-! Realize the finitely many coordinates needed in both frames by one field. Pointwise covariance on genuine fields then gives pointwise covariance on every chart record. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Placement

open MeasureTheory Filter Reference
open Critical
open QFTInfra.Foundation (Point)
open UniqueCFT.Report (Law)
open Recovery.Smooth.Exterior
open Meet.Restart (Tight)
open scoped Classical Topology


variable {A I : Type} [Fintype A] {U : Reader A}
open Recovery.Smooth.Exterior.Ball (Compact read values measurable_values)


open Finset
variable {Φ : Point 2 → Point 2} {w : Point 2 → ℝ} {g : Index → SpinTest 2}

open Recovery.Letter.Restart.Symmetry (Group3 point point_linear spin site)
open Meet.Restart.Tagged.Omit (transform spatial internal)
variable {G C : Group3} {Ψ : Point 2 → Point 2} {v : Point 2 → ℝ}
    {q : Index → SpinTest 2} {x : Point 2}

open Recovery.Layer.Band.Tree (child child_mem offset)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter.Restart.Symmetry (embed_site)
open Recovery.Letter.Restart (wide)
variable {m n k : ℕ} {y z : Site}

open Selection.Letter.Packet.Field (origin)
open Selection.Letter.Packet.Field.Symmetry (Covariant)
variable {β : Group3 →* Equiv.Perm A} {p : Decoder Index A} {L : Finset Index} {Δ : ℝ}

theorem turn_mass (hu : Covariant β U) (C : Group3) (ω : Field 2) (x : A) :
    (U.law (transform C ω)).mass ((β C).symm x) = (U.law ω).mass x := by
  have hz : site C.1 0 = 0 := by
    have hh := Recovery.Letter.Restart.Symmetry.site_add C.1 0 0
    rw [zero_add] at hh
    exact (add_left_cancel (hh.symm.trans (add_zero _).symm))
  simpa only [hz,origin] using hu C ω 0 x

theorem Correspond.mass (h : Correspond G C Φ Ψ w v)
    (hg : Pullback Φ w g) (hq : Pullback Ψ v q)
    (hp : Uses p L) (hu : ∀ ω, p.law (values tests ω) = U.law ω) (hβ : Covariant β U)
    (ha : Align C m n z y) (Δ : ℝ) (ω : Field 2) (x : A) :
    (bottom Δ m p (values q (transform G ω)) n y).mass ((β C).symm x) =
      (bottom Δ m p (values g ω) n z).mass x := by
  let M := L ∪ L.image (turnIndex C)
  obtain ⟨η,hη⟩ := hg.realize (M.image (address m n z)) ω
  have hs (i : Index) (hi : i ∈ M) :
      values tests (zoom Δ m n z η) i = tree Δ m (values g ω) n z i := by
    rw [← tree_values,tree_address,tree_address]
    exact congrArg (_ * ·) (hη _ (mem_image_of_mem _ hi))
  have ht (i : Index) (hi : i ∈ L) :
      values tests (transform C (zoom Δ m n z η)) i = tree Δ m (values q (transform G ω)) n y i := by
    have hh := hs (turnIndex C i) (mem_union_right _ (mem_image_of_mem _ hi))
    rw [tree_address,← ha] at hh
    rw [tree_address]
    refine hh.trans (congrArg (_ * ·) ?_)
    exact congrArg ω (h.test hg hq _).symm
  rw [bottom,bottom,← hp _ _ ht,← hp _ _ (fun i hi => hs i (mem_union_left _ hi)),hu,hu]
  exact turn_mass hβ C _ x

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Placement
end
