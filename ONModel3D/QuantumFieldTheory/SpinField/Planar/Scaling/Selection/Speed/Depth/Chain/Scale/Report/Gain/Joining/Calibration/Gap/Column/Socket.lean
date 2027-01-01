module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Release.Whole
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Column.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Physical.Pair

/-! A whole column tested against the unmerged sites of the parent
can be read through its unique open slot. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Column

open Network Network.Flow Finset Function
open Slot (Mass Room point pairing)
open Letter.Period.Magnetic
open Initial.Place (Open reading)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u γ : ℝ} {η : Wide}
    (h : Room F u η γ) (o : F.Tables) (l : ℕ)
    {O : Family} (hO : Mark.Book.Remote F O)
    (hi : Initial.Place.Invariant F (Flow.value F.cost F.period_pos o η.width))
    {n : ℕ} {P : Placement.Layout F u u n} {i : Fin n}
local notation "E" => Mass F u

include hO hi in
theorem exchange (hp : Open P i) (V : Fin n → E) (x y : E)
    (hr : ∀ A : Family, Mark.Book.Remote F A →
      pairing h.fit.one h.upper η A o (F.slice o η.width) x =
      pairing h.fit.one h.upper η A o (F.slice o η.width) y) :
    reading h o l O P (update V i x) = reading h o l O P (update V i y) := by
  refine Initial.Place.mixed η i x y (Initial.Place.separate h o l O P)
    (Initial.Place.separate h o l O P) (fun z => ?_) V
  rw [Initial.Place.larger h o l hO hi hp z,Initial.Place.larger h o l hO hi hp z]
  exact hr _ (Initial.Place.socket_remote hp h z l hO)

variable {m M N a : ℕ} (Y : Fan F m M N n u)

include hO hi in
theorem socket (ha : a ≤ M) (hn : a ≠ 0) (hσ : Y.b.fraction + u ≤ 1)
    (hr : ‖Y.x Y.k‖ + (Report.tile F m M).val ≤ u)
    (V : Fin n → E) (x y : E)
    (he : ∀ A : Family, Mark.Book.Remote F A →
      pairing h.fit.one h.upper η A o (F.slice o η.width) x =
      pairing h.fit.one h.upper η A o (F.slice o η.width) y) :
    reading h o l O (Y.raw ha) (update V Y.k x ∘ Y.index (Y.future a)) =
    reading h o l O (Y.raw ha) (update V Y.k y ∘ Y.index (Y.future a)) := by
  have hu := Y.raw_open ha hn hσ hr
  have hh (z : E) : update V Y.k z ∘ Y.index (Y.future a) =
      update (V ∘ Y.index (Y.future a)) (Y.slot (Y.future a)) z := by
    have he := Array.aligned (Y.index_injective _) V (Y.slot (Y.future a)) z
    rwa [Y.index_slot] at he
  rw [hh,hh]
  exact exchange h o l hO hi hu _ x y he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Column
end
