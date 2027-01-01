module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Trial.Stack

/-! Each registered position of the private channel is the
same position in the full physical word after dilation. -/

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

open Letter.Period.Magnetic.Report (zone Step vacuum)
open Letter.Period.Magnetic.Recovery
open Acceleration.Support (Space)

variable {A Θ : Type} [Fintype A] [Fintype Θ] {Δ σ : ℝ}
    (S : Step F u Δ σ m A Θ) {K : Reference.Channel (width m) A}
    (Y : A → Mass F u)
variable (D : Grading F m) (hu : u < 1/2) (hp : 1 ≤ F.protect) (θ : Wide)
    (e : Fin n ↪ Grid m)
open Letter.Period.Magnetic.Initial (Separate Tested product_tested)
open Letter.Period.Magnetic.Initial.Place (blank stack_mem)
open Letter.Period.Magnetic.Recovery.Seed (separate_eq)
open Acceleration.Support (point single toSingle Fiber)
open Mark.Tree (nodes mem_nodes)
variable {O : Space F ((scale F ℓ).val/2) (scale F ℓ).val {0} →L[ℝ] ℝ}
open Letter.Period.Magnetic.Placement (place shift stack)
open QFTInfra.Foundation (Point)
open Critical (Spacing)

theorem zone_point (x : Full.Child m S.r → Slot.Local F u) :
    single r ((layout ℓ S.grading S.region.small (active m S.r)).assemble x) =
      Precision.Seed.Shrink.graph ℓ S.region.small ((Full.layout S).assemble x) := by
  apply Subtype.ext
  change stack _ = place 0 (scale F ℓ) (stack _)
  rw [place_stack]
  apply congrArg stack
  funext i
  exact (place_comp ((Full.layout S).center i) ((Full.layout S).scale i) (scale F ℓ)
    (x i).val).symm

theorem zone_atom (x : Full.Child m S.r → Slot.Local F u) :
    assemble ℓ S.grading S.region.small S.protect S.η (active m S.r) (Slot.point S.η ∘ x) =
      Precision.Seed.Shrink.push ℓ S.region.small S.protect S.η
        (Full.productMap S (Slot.point S.η ∘ x)) := by
  simp only [Function.comp_def,assemble_point,Full.productMap,
    Letter.Period.Magnetic.Placement.Layout.product_point,Precision.Seed.Shrink.push_point,zone_point]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Chart.Child
end
