module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Restriction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Transport

/-! Restrict a position-resolved kernel to the unmarked sector.
Localization is tested before rebundling, on the bare insertions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed

open MeasureTheory Network Network.Flow
open Letter.Period.Magnetic (N)
open Acceleration.Support (Fiber Space)
open Acceleration.Start (tag chart Token measurable_tag measurable_chart)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u r B : ℝ} {X Y : Finset Site}
    {η θ : Wide} {l k m n : ℕ}

open Acceleration.Start (Insertion)

namespace Bare

variable (D : Bare F u r X η θ B)

def unmarked : Insertion F u r X η θ B where
  run a i w := reduce F u r X (D.visit a i (mark w))
  one := D.one
  room := D.room
  test a i f := (D.test_visit a i (N.pre restrict measurable_restrict f)).comp measurable_mark
  support a i w := reduce_mem (D.visit_mem a i (mark w))
  cost a ha hb i w := (N.reindex_bound _ _ _).trans (D.visit_bound a ha hb i (mark w))

def Located : Prop :=
  ∀ a i (w : Token F u r X) (f : Table.Map (Site × Fiber F u r X)),
    (∀ z, z.2 ∈ valid (track (tag w) z).1 → f z = 0) → N.eval _ (D.run a i (chart w)) f = 0

theorem agrees (h : D.Located) : D.Agrees D.unmarked := by
  intro a i w
  symm
  apply embed_reduce
  intro f hf
  rw [visit,N.eval_reindex]
  apply h a i w
  intro z hz
  rw [N.pre_apply]
  exact hf (track (tag w) z) hz

end Bare

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed
end
