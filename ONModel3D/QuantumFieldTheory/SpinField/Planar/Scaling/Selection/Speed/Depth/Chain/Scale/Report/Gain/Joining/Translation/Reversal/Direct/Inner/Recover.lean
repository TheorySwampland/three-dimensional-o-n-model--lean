module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Inner.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Single

/-! Lower the analytic word arc at a strictly interior support, and recover the identical entry in the original half-cell aperture. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Chart.Child

open Finset Network Network.Flow
open Letter.Period.Magnetic (N)
open Letter.Period.Magnetic.Placement (Layout)
open Letter.Period.Magnetic.Packing (Grid)
open Letter.Period.Magnetic.Report (Grading mesh_pos)
open Network.Flow.Slot (scale Mass)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Layer.Match.Stair (norm_point)
open Recovery.Letter (Word)
open Acceleration.Support (Space toSingle)
open Acceleration.Start (includeCell drop)
open scoped Classical Topology

variable {κ A : Type} {F : Frame κ} {u v : ℝ} {n m : ℕ}
    (ℓ : ℕ) (D : Grading F m) (hu : u < 1/2) (hp : 1 ≤ F.protect)
    (θ : Wide) (Y : A → Mass F u)
local notation "r" => Subtype.val (scale F ℓ)

set_option maxHeartbeats 850000

open Letter.Period.Magnetic.Recovery (reprice)
open Acceleration.Start (drop_include)

variable {θ} {η : Wide} (hw : η.val ≤ θ.val)

theorem drop_packed (w : Word A m) :
    Acceleration.Start.drop F (r*inside m u) r {0} hw (packed ℓ D hu hp θ Y w) =
      packed ℓ D hu hp η (reprice (le_refl u) hw ∘ Y) w := by
  rw [packed,drop_local,lower_layout]
  rfl

theorem recover_packed (w : Word A m) :
    includeCell F r (packed_lt (F := F) (m := m) ℓ hu).le (Finset.Subset.refl {0})
      (packed ℓ D hu hp η (reprice (le_refl u) hw ∘ Y) w) =
      Acceleration.Start.drop F (r/2) r {0} hw (word ℓ D hu hp θ Y w) := by
  rw [← drop_packed,← drop_include,include_packed]

theorem recover_arc {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
    {Z : B → A → Mass F u} (hZ : Z 0 = Y) (w : Word A m) :
    includeCell F r (packed_lt (F := F) (m := m) ℓ hu).le (Finset.Subset.refl {0})
      (Acceleration.Start.drop F (r*inside m u) r {0} hw
        (packed ℓ D hu hp θ (Z 0) w)) =
      Acceleration.Start.drop F (r/2) r {0} hw (word ℓ D hu hp θ Y w) := by
  rw [hZ,← drop_include,include_packed]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Chart.Child
end
