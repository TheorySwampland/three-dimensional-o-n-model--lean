module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Trial.Pad
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Lift.Push

/-! Reduce the private word to the update on its active sites,
with the same physical placement and the same letter masses. -/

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

theorem channel (hi : Meet.Mixing.Interior K) (hk : S.weights.Realizes K S.mark S.r)
    (hY : ∑ a, Y a = vacuum F u S.η) {O : Space F (r/2) r {0} →L[ℝ] ℝ}
    (ho : Clean ℓ S.grading S.region.small S.protect S.η (active m S.r) O) (c : A) :
    O (Lift.push (Meet.Terminal.rule hi 0)
      (word ℓ S.grading S.region.small S.protect S.η Y) c) =
      O (∑ x : Full.Child m S.r → A, Full.probability K c x •
        assemble ℓ S.grading S.region.small S.protect S.η (active m S.r) (Y ∘ x)) := by
  simp only [Lift.push,private_mass S hi hk]
  exact trim ℓ Y S.grading S.region.small S.protect S.η (active m S.r) hY ho
    (Full.probability K c)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Chart.Child
end
