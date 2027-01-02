module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Spatial.Lowering
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Free.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Raise.Child
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Product.Test

/-! Every separately tested slot of a passive lattice product stays tested after weakening its price. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin

open Finset Function Network Network.Flow Acceleration Calibration
open Scaling.Selection.Letter.Period.Magnetic (N)
open Scaling.Selection.Letter.Period.Magnetic.Initial (Tested Separate)
open Scaling.Selection.Letter.Period.Magnetic.Recovery (reprice reprice_point reprice_tested)
open Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed (separate_eq)
open Slot (Mass)
open Support (Space Fiber Layout toSingle)
open scoped Classical Topology

variable {κ : Type} {F : Frame κ} {u v r s : ℝ} {X : Finset Site}
    {η θ : Wide} {n : ℕ} (L : Layout F u v r s (fun _ : Fin n => {0}) X)
    (hA : 1 ≤ F.protect) (hu : u < 1/2)

theorem idle_separate (θ : Wide) {T : Space F v s X →L[ℝ] ℝ} (ht : Tested T) :
    Separate (fun z : Fin n → Mass F u => T (L.product θ hA hu (toSingle r ∘ z))) := by
  intro z i
  have hc : Tested ((T.comp ((L.product θ hA hu).toContinuousLinearMap
      (toSingle r ∘ z) i)).comp (toSingle r)) :=
    Turn.tested_reindex _ _ (Turn.tested_slot L θ hA hu ht _ i)
  obtain ⟨f,hf⟩ := hc
  refine ⟨f,fun M => ?_⟩
  have he : toSingle r ∘ update z i M = update (toSingle r ∘ z) i (toSingle r M) := by
    funext j
    by_cases hj : j = i <;> simp [hj]
  dsimp only
  rw [he]
  exact hf M

theorem separate_reprice (hw : η.val ≤ θ.val) {f : (Fin n → Mass F u) → ℝ}
    (hf : Separate f) :
    Separate (fun z : Fin n → Mass F u => f (reprice (le_refl u) hw ∘ z)) := by
  intro z i
  obtain ⟨g,hg⟩ := hf (reprice (le_refl u) hw ∘ z) i
  obtain ⟨p,hp⟩ := reprice_tested (le_refl u) hw g
  refine ⟨p,fun M => ?_⟩
  have he : reprice (le_refl u) hw ∘ update z i M =
      update (reprice (le_refl u) hw ∘ z) i (reprice (le_refl u) hw M) := by
    funext j
    by_cases hj : j = i <;> simp [hj]
  dsimp only
  rw [he]
  exact (hg _).trans (hp _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin
end
