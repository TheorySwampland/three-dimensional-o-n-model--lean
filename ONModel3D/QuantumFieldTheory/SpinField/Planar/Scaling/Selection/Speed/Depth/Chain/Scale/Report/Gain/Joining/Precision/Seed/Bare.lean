module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Mark
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Insertion

/-! Record the site of a local insertion before deciding whether
it creates a new visit. Reindexing labelled graphs does not increase
the norm and preserves measurability against arbitrary tests. -/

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

structure Bare (F : Frame κ) (u r : ℝ) (X : Finset Site) (η θ : Wide) (B : ℝ) where
  run : Wide → ℕ → Fiber F u r X → N (Site × Fiber F u r X)
  one : 1 ≤ B
  room : η.val < θ.val
  test : ∀ a i f, Measurable fun w => N.eval _ (run a i w) f
  cost : ∀ a : Wide, η.val ≤ a.val → a.val ≤ θ.val → ∀ i w,
    ‖run a i w‖ ≤ (X.card + Slot.size F w.val) * B^(i+1)

namespace Bare

def track (Y : Finset Site) (w : Site × Fiber F u r X) : Mark F u r X :=
  (if w.1 ∈ X then insert w.1 Y else Y,w.2)

theorem measurable_track (Y : Finset Site) :
    Measurable (track (F := F) (u := u) (r := r) (X := X) Y) :=
  measurable_from_prod_countable_right fun x =>
    (measurable_const (a := if x ∈ X then insert x Y else Y)).prodMk measurable_id

theorem track_card (Y : Finset Site) (w : Site × Fiber F u r X) :
    (track Y w).1.card ≤ Y.card + 1 := by
  simp only [track]
  split
  · exact Finset.card_insert_le _ _
  · exact Nat.le_succ _

variable (D : Bare F u r X η θ B)

def visit (a : Wide) (i : ℕ) (w : Mark F u r X) : N (Mark F u r X) :=
  N.reindex (track w.1) (measurable_track w.1) (D.run a i w.2)

theorem test_visit (a : Wide) (i : ℕ) (f : Table.Map (Mark F u r X)) :
    Measurable fun w => N.eval _ (D.visit a i w) f := by
  refine measurable_from_prod_countable_right fun Y => ?_
  exact D.test a i (N.pre (track Y) (measurable_track Y) f)

theorem visit_mem (a : Wide) (i : ℕ) (w : Mark F u r X) :
    D.visit a i w ∈ flag F u r X (w.1.card + 1) := by
  intro f hf
  rw [visit,N.eval_reindex,show N.pre (track w.1) (measurable_track w.1) f = 0 from
    Table.ext (fun z => by rw [N.pre_apply]; exact hf _ (track_card _ z)),map_zero]

theorem visit_bound (a : Wide) (ha : η.val ≤ a.val) (hb : a.val ≤ θ.val)
    (i : ℕ) (w : Mark F u r X) :
    ‖D.visit a i w‖ ≤ (X.card + Slot.size F w.2.val) * B^(i+1) :=
  (N.reindex_bound _ _ _).trans (D.cost a ha hb i w.2)

end Bare

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed
end
