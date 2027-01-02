module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Visit.Retain

/-! Place all retained local graphs before testing them against either the original magnetic vacuum or a fixed graph on the other copy. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Mirror

open Finset MeasureTheory Critical Reference Network Network.Flow
open Recovery.Layer.Match
open Letter.Period.Magnetic.Placement (Layout)
open Letter.Period.Magnetic.Report (Grading)
open Acceleration.Support (Space toSlot toSingle)
open Precision.Chart.Child (display word indices)
open Precision.Visit (together flatten_word)
open Recovery.Letter (Word)
open Network.Flow.Slot (scale Mass)
open scoped Classical

variable {κ A : Type} {F : Frame κ}
    {m : ℕ} {V : Finset Site} {u b : ℝ} (ℓ : ℕ)
    (θ : Wide) (hA : 1 ≤ F.protect) (hs : (scale F ℓ).val/2 < 1/2)
    (M : Layout F ((scale F ℓ).val/2) b V.card)
local notation "r₀" => Subtype.val (scale F ℓ)
local notation "E₀" => Space F (r₀/2) r₀ {0}

def pack : ContinuousMultilinearMap ℝ (fun _ : ↥V => E₀) (Mass F b) :=
  ContinuousMultilinearMap.domDomCongr V.equivFin.symm
    ((M.product θ hA hs).compContinuousLinearMap (fun _ => toSlot r₀))

theorem display_pack (R : Mass F b →L[ℝ] ℝ) (Y : ↥V → E₀) :
    display ℓ θ hA hs M R Y = R (pack ℓ θ hA hs M Y) := rfl

theorem pack_word (G : Grading F m) (hu : u < 1/2) (Y : A → Mass F u) (x : ↥V → Word A m) :
    pack ℓ θ hA hs M (fun i => word ℓ G hu hA θ Y (x i)) =
      M.product θ hA hs (fun i =>
        (Precision.Chart.Child.layout ℓ G hu (indices m).toEmbedding).product θ hA hu
          (Y ∘ Precision.Visit.panel x i)) := by
  let T := Precision.Chart.Child.layout ℓ G hu (indices m).toEmbedding
  change M.product θ hA hs (fun i => toSlot r₀
    (toSingle r₀ (T.product θ hA hu (Y ∘ Precision.Visit.panel x i)))) = _
  simp only [Acceleration.Support.toSlot_single,T]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Mirror
end
