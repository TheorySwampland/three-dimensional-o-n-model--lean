module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Visit.Cell

/-! All active children can be read under a single numbering,
with the original joint law of the parent field unchanged. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Visit

open Network Network.Flow Finset
open Critical (Spacing)
open QFTInfra.Foundation (Point)
open Letter.Period.Magnetic.Placement (Layout)
open Letter.Period.Magnetic.Initial (Separate Tested)
open Letter.Period.Magnetic.Recovery.Seed (frameAt slot_nodes act_compose)
open Network.Flow.Slot (Mass Local)
open scoped Classical

variable {κ : Type} {F : Frame κ} {q u v : ℝ} {n k : ℕ}
    (L : Layout F u v n) (H : Layout F q u k)
open MeasureTheory Critical Reference
open Letter.Period.Magnetic.Initial.Window (View)
open Letter.Period.Magnetic.Report (Step)
open Letter.Period.Magnetic.Recovery
open Letter.Packet.Field (child)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open UniqueCFT.Report (Law)
open Stress.Multiple.Expansion.Window (placeTest_comp)
variable {m : ℕ} {A Θ : Type} [Fintype A] [Fintype Θ] {Δ σ : ℝ}
    (S : Step F u Δ σ m A Θ) {K : Channel (width m) A} {μ : FieldLaw 2}
    (hμ : Stress.ConformalLaw μ Δ)

def moved (w : Fin n → Field 2 → Field 2)
    (l : Fin (n*(Letter.Period.Magnetic.Report.zone m S.r).card)) (ω : Field 2) :=
  child Δ m (w (finProdFinEquiv.symm l).1 ω)
    (Full.position m S.r (finProdFinEquiv.symm l).2)

include hμ in
theorem viewed {w : Fin n → Field 2 → Field 2}
    (hw : ∀ i, View μ Δ (L.scale i) (L.center i) (w i)) :
    ∀ l, View μ Δ ((together L (Full.layout S)).scale l)
      ((together L (Full.layout S)).center l) (moved S w l) := by
  intro l
  obtain ⟨⟨i,j⟩,rfl⟩ := finProdFinEquiv.surjective l
  unfold moved
  simp only [together,position,size,Equiv.symm_apply_apply,active_center,active_scale]
  exact Visit.cell hμ (hw i) (Chart.Child.active m S.r j)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Visit
end
