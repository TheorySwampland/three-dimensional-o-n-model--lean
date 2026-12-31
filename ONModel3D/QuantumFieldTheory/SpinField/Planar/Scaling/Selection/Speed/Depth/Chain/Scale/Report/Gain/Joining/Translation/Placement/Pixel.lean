module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Placement.Separate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Shrink
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Identify.Window

/-! The transport of a finite rule needs only finitely many pixels of the original lattice. Distinct descendants have disjoint pixel sets. -/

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

open Stress.Fixed.Construction.Mesh.Root (embed)
open Stress.Fixed.Construction.Mesh.Height (embed_norm)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Recovery.Letter (Word)
open Recovery.Letter.Restart (wide)
open Selection.Letter.Packet.Sensor (D step)
open Stress
variable {m : ℕ} {H : Word A m → Law A} {p : Decoder Index A} {Δ : ℝ}

open Recovery.Layer.Band.Tree (child child_mem offset)
open Stress.Fixed.Construction.Mesh.Root
variable {i j : Index} {y z : Site} {x : Point 2} {n : ℕ}

open Experiment.Reading (shrink reciprocalWidth)
open Recovery.Strong.Mesh (field)
open Planar.Recovery (location)
variable {g : Index → SpinTest 2} {L : Finset Index} {a : Spacing}
    {S : LatticeFamily} {b : Spacing → Spacing}

def Uses (p : Decoder Index A) (L : Finset Index) : Prop :=
  ∀ x y, (∀ i ∈ L, x i = y i) → p.law x = p.law y

theorem Fixed.uses (hp : Fixed p) : ∃ L, Uses p L := by
  obtain ⟨J,t,u,f,_,he⟩ := hp
  refine ⟨Finset.univ.image u,fun x y h => ?_⟩
  rw [he,he]
  exact congrArg f (funext fun j => h _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)))

def pixelMesh (m : ℕ) (a : Spacing) : Spacing :=
  ⟨(width m:ℝ)⁻¹ * a.val,mul_pos (inv_pos.mpr (Nat.cast_pos.mpr (width_pos m))) a.property⟩

theorem pixel_location (m : ℕ) (a : Spacing) (y : Site) :
    location (pixelMesh m a) y = (reciprocalWidth m).val • location a y := by
  ext i
  exact mul_assoc _ _ _

def points (m n : ℕ) (z : Site) (g : Index → SpinTest 2) (L : Finset Index) (a : Spacing) :=
  location (pixelMesh m a) ⁻¹' region m n z g L

theorem points_finite (hg : ∀ i, HasCompactSupport ⇑(g i)) :
    (points m n z g L a).Finite := by
  refine (Set.finite_iUnion (fun i : ↥L =>
    Current.Lattice.Identify.location_finite (hg (address m n z i.val)) (pixelMesh m a))).subset ?_
  rintro y ⟨i,hi,hy⟩
  exact Set.mem_iUnion.mpr ⟨⟨i,hi⟩,subset_tsupport _ hy⟩

theorem points_disjoint (hg : Reflects g) (he : ancestor m n y = ancestor m n z) (hne : y ≠ z) :
    Disjoint (points m n y g L a) (points m n z g L a) :=
  Set.disjoint_left.mpr fun _ hy hz => hne (hg.separate he hy hz)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Placement
end
