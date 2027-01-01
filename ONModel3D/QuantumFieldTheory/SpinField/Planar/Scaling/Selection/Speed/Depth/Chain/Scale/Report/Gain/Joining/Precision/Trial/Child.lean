module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Trial.Grid

/-! Use all the original private inputs for a word. The
product is valued in the same priced space used for the corrected
letter and for the menu. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Chart.Child

open Finset Network Network.Flow
open Letter.Period.Magnetic (N)
open Letter.Period.Magnetic.Placement (Layout)
open Letter.Period.Magnetic.Packing (Grid gap_lower)
open Letter.Period.Magnetic.Report (center site site_inj Grading mesh_pos center_gap)
open Network.Flow.Slot (scale scale_lattice scale_le_one Mass)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Layer.Match.Stair (norm_point)
open Recovery.Letter (Word)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u v : ℝ} {n m : ℕ}
    (ℓ : ℕ)
local notation "r" => Subtype.val (scale F ℓ)

open Acceleration.Support (Space toSingle)
variable (D : Grading F m) (hu : u < 1/2) (hp : 1 ≤ F.protect) (θ : Wide)

def assemble (e : Fin n ↪ Grid m) : Mass F u [×n]→L[ℝ] Space F (r/2) r {0} :=
  (toSingle r).compContinuousMultilinearMap ((layout ℓ D hu e).product θ hp hu)

def indices (m : ℕ) := (box m).equivFin.symm

variable {A : Type} (Y : A → Mass F u)

def word (w : Word A m) : Space F (r/2) r {0} :=
  assemble ℓ D hu hp θ (indices m).toEmbedding (fun i => Y (w (indices m i)))

theorem assemble_point (e : Fin n ↪ Grid m) (x : Fin n → Slot.Local F u) :
    assemble ℓ D hu hp θ e (fun i => Slot.point θ (x i)) =
      Acceleration.Support.point θ (Acceleration.Support.single r ((layout ℓ D hu e).assemble x)) := by
  change toSingle r ((layout ℓ D hu e).product θ hp hu _) = _
  rw [Letter.Period.Magnetic.Placement.Layout.product_point,toSingle,Slot.point,
    map_smul,N.reindex_dirac]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Chart.Child
end
