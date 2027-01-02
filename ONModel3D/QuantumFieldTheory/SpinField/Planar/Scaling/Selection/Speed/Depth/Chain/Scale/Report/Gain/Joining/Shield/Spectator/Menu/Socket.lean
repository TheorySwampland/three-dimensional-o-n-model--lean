module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Trial.Many

/-! Equality on all remote tests allows a change at every leg of an
open layout. The two color families can depend on the sampled table. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Chart.Child

open Finset Network Network.Flow
open Slot (Mass pairing)
open Letter.Period.Magnetic.Placement (Layout)
open Letter.Period.Magnetic.Initial (Separate product_tested)
open Letter.Period.Magnetic.Initial.Place (Invariant mixed)
open Letter.Period.Magnetic.Recovery (Exterior)
open Letter.Period.Magnetic.Recovery.Full (socket_remote)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u v γ : ℝ} {n : ℕ} {θ : Wide}
    {W : Flow.Family} {o : F.Tables}

theorem pairing_slice (hA : 1 ≤ F.protect) (hu : u < 1/2)
    (θ : Wide) (W : Flow.Family) (o : F.Tables) (x : Table.Map F.Tone) :
    pairing hA hu θ W (F.put o θ.width x) (F.slice (F.put o θ.width x) θ.width) =
      pairing hA hu θ W o x := by
  rw [pairing,Slot.readAt,F.put_slice]
  rfl

theorem mobile_product (h : Slot.Room F u θ γ) (L : Layout F u v n)
    (hw : Exterior F v W) (hv : v < 1/2)
    (hi : Invariant F (Flow.value F.cost F.period_pos o θ.width))
    (Z Z' : Fin 2 → Mass F u)
    (he : ∀ O, Mark.Book.Remote F O → ∀ j, pairing h.fit.one h.upper θ O o
      (F.slice o θ.width) (Z j) = pairing h.fit.one h.upper θ O o (F.slice o θ.width) (Z' j))
    (hc : ∀ j, Letter.Period.Magnetic.Recovery.Full.Open L j) (c : Fin n → Fin 2) :
    pairing h.fit.one hv θ W o (F.slice o θ.width) (L.product θ h.fit.one h.upper (Z ∘ c)) =
      pairing h.fit.one hv θ W o (F.slice o θ.width) (L.product θ h.fit.one h.upper (Z' ∘ c)) := by
  let P := (pairing h.fit.one hv θ W o (F.slice o θ.width)).compContinuousMultilinearMap
    (L.product θ h.fit.one h.upper)
  have ht : Separate (F := F) (u := u) (n := n) (fun x => P x) :=
    fun x i => product_tested L θ h.fit.one h.upper x i
      (Slot.readAt h.fit.one hv θ W o (F.slice o θ.width))
  refine Chart.replace_all P (Z ∘ c) (Z' ∘ c) (fun Y j => ?_)
  refine mixed θ j _ _ ht ht (fun x => ?_) Y
  refine (one_input h.fit.one h.upper L hw hv o hi j x _).trans ?_
  exact (he _ (socket_remote L x j h.fit.one hw (hc j)) (c j)).trans
    (one_input h.fit.one h.upper L hw hv o hi j x _).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Chart.Child
end
