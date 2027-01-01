module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Trial.Zone

/-! Lift the one-zone placement identity from point masses to
the stationary measures before forming any signed linear combination. -/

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

theorem pushed_test (ho : Tested O) :
    Tested (fun M => O (Precision.Seed.Shrink.push ℓ hu hp θ M)) := by
  obtain ⟨t,ht⟩ := ho
  simp only [ht,Precision.Seed.Shrink.push,N.eval_push]
  exact ⟨_,fun _ => rfl⟩

theorem update_tested (ho : Tested O) :
    Separate (F := F) (u := u) (n := (zone m S.r).card)
      (fun X => O (Precision.Seed.Shrink.push ℓ S.region.small S.protect S.η
        (Full.productMap S X))) := by
  obtain ⟨t,ht⟩ := pushed_test ℓ S.region.small S.protect S.η ho
  intro Y i
  obtain ⟨p,hp⟩ := product_tested (Full.layout S) S.η S.protect S.region.small Y i t
  exact ⟨p,fun M => (ht _).trans (hp M)⟩

theorem dilated (ho : Tested O) (X : Full.Child m S.r → Mass F u) :
    O (assemble ℓ S.grading S.region.small S.protect S.η (active m S.r) X) =
      O (Precision.Seed.Shrink.push ℓ S.region.small S.protect S.η (Full.productMap S X)) :=
  separate_eq S.η (assembled_test ℓ S.grading S.region.small S.protect S.η (active m S.r) ho)
    (update_tested ℓ S ho) (fun x => congrArg O (zone_atom ℓ S x)) X

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Chart.Child
end
