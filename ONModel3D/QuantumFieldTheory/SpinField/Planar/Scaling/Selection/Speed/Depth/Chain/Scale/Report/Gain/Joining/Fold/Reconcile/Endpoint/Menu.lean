module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Endpoint.Panel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Endpoint.Measurement

/-! Identify both measured menus with their weighted physical patterns. The outside menu is available also at the top endpoint. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Endpoint

open Network Network.Flow WordJet TreeJet Finset PowerSeries
open Critical (Spacing)
open Flow.Mark (Book)
open Relay.Restore (positions)
open QFTInfra.Foundation (Point radius)
open scoped Classical

variable {κ Ω : Type} [Fintype κ] {b : Book κ} {F : Frame κ}

open Critical Reference
open Relay.Layout (level mark Readout)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Stress.Insertion.Radial (Word)

variable {A : Type} [Fintype A] {m N j B n i : ℕ} {R ρ r : Spacing} {ε : ℝ}
    {K : Channel (width m) A} {p : Site}
    (h : Relay.Layout.Context K N j B n p R ρ F b ε r)
    (Q : Model (↥(Relay.Layout.domain m j) → A))
    (f : ℕ → Readout A Direction m N j ρ) (g : ℕ → Readout A ℝ m N j ρ)

variable [DecidableEq κ]

theorem system_inside (he : F.ends = b.ends) (hi : i < n) (a : κ) :
    (h.system Q f g).inside i a = front F.ends (measured h f i) a := by
  rw [h.system_inside Q f g hi,he,front_sum,Menu.value]
  symm
  refine sum_congr rfl fun w _ => ?_
  have hz := family h f hi.le w.val.val w.val.val.point
    (fun l => (w.val.property l).2.le.trans (b.small.trans (by norm_num))) (h.front hi.le a w)
  change C (b.inner a w.val) • (∏ l, measured h f i (w.val.val.point l) (w.val.val.label l)) = _
  rw [hz]
  rfl

theorem system_outside (he : F.ends = b.ends) (hi : i ≤ n) (a : κ) :
    (h.system Q f g).outside i a = rear F.ends (measured h f i) a := by
  rw [h.system_terminal Q f g hi,he,rear_sum,Menu.value]
  symm
  refine sum_congr rfl fun w _ => ?_
  have hz := family h f hi w.val.val w.val.val.outer
    (fun l => (Pattern.inverted_high w.val l).2.le) (h.rear hi a w)
  change C (b.outer a w.val * (w.val.val.scale b.base)⁻¹) •
    (∏ l, measured h f i (w.val.val.outer l) (w.val.val.label l)) = _
  rw [hz]
  rfl

theorem system_inverse (hi : i < n) (a c : κ) :
    (h.system Q f g).inverse i a c =
      Arm.inverse (Matrix.of fun j k => Q.law
        ((h.system Q f g).outside i j * (h.system Q f g).inside i k)) a c := by
  rw [h.system_inverse Q f g hi]
  simp only [h.system_inside Q f g hi,h.system_outside Q f g hi]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Endpoint
end
