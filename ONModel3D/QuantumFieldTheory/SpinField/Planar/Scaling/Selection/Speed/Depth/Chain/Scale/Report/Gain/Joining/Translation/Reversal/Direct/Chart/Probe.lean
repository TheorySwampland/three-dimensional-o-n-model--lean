module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Chart.Normal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Spatial.Tensor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Single

/-! Each variable retained inside the actual vacuum chart is tested, even when the other slots contain non-atomic measures. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Insertion

open Finset Filter Network Network.Flow Acceleration
open Acceleration.Support (Space Fiber point unit slot toSlot)
open Scaling.Selection.Letter.Period.Magnetic (N)
open Scaling.Selection.Letter.Period.Magnetic.Initial (Tested)
open Function (update update_self update_of_ne)
open scoped Classical Topology

variable {κ A : Type} {F : Frame κ} {u r : ℝ} {X Y : Finset Site} {θ : Wide} {M ℓ n : ℕ}

set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 160000


open Scaling.Selection.Letter.Period.Magnetic.Initial.Place (Invariant)

local notation "r₀" => Subtype.val (Slot.scale F ℓ)
local notation "E₀" => Acceleration.Support.Space F (r₀/2) r₀ {0}
local notation "W₀" => Fiber F (r₀/2) r₀ {0}

variable {hA : 1 ≤ F.protect} {hs : (Slot.scale F ℓ).val/2 < 1/2}
    {o : F.Tables}
    {O : ContinuousMultilinearMap ℝ (fun _ : ↥(box M) =>
      Acceleration.Support.Space F ((Slot.scale F ℓ).val/2) (Slot.scale F ℓ).val {0}) ℝ}
    (ho : Joining.Precision.Probe.Direct θ hA o ℓ hs M O)

open Scaling.Selection.Letter.Period.Magnetic.Initial (product_tested)
open Precision.Chart.Child (display display_at)

include ho in
set_option maxHeartbeats 1800000 in
theorem tested (y : ↥(box M) → E₀) (j : ↥(box M)) :
    Tested (O.toContinuousLinearMap y j) := by
  obtain ⟨n,hV,hd,hp,hv,rfl⟩ := ho
  let D := Precision.Visit.chartLayout ℓ hV hd hp (Precision.Visit.border hV)
  let i := (box M).equivFin j
  let z := toSlot r₀ ∘ y ∘ (box M).equivFin.symm
  obtain ⟨T,hT⟩ := Precision.Visit.cylinder_tested hA hv θ o
  obtain ⟨U,hU⟩ := product_tested D θ hA hs z i T
  refine ⟨N.pre (Support.slot (r := r₀)) Support.measurable_slot U,fun a => ?_⟩
  rw [display_at,hT]
  exact hU (toSlot r₀ a)

include ho in
theorem padded (hY : Y ⊆ box M) :
    Regular (fun x : Fin Y.card → E₀ => O (put Y (point θ (unit F (r₀/2) r₀ {0})) x)) := by
  intro x i
  let e := Acceleration.Support.point θ (Acceleration.Support.unit F (r₀/2) r₀ {0})
  have he (a : E₀) : O (put Y e (update x i a)) = O (update (put Y e x) (index hY i) a) :=
    congrArg O (put_update hY e x i a)
  change Tested (fun a => O (put Y e (update x i a)))
  rw [funext he]
  exact tested ho (put Y e x) (index hY i)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Insertion
end
