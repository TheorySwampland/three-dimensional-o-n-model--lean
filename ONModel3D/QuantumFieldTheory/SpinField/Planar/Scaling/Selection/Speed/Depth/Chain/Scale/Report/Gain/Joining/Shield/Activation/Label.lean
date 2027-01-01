module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Activation.Record
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Bare

/-! A private activation fixes one value at one site. Carry these
values separately from the magnetic graph, so the test can still
read every previously activated position. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter

open Finset
open scoped Classical

namespace Activation

open Network Network.Flow MeasureTheory
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Support (Fiber Space)
open Acceleration.Start (cost_nonneg)

variable {κ I Z : Type} [Fintype I] [Fintype Z] [DecidableEq I]
    {F : Frame κ} {η θ : Wide} {u r B C : ℝ} {X : Finset Site}

structure Label (I Z : Type) where
  seen : Finset I
  value : I → Z

namespace Label

instance : MeasurableSpace (Label I Z) := ⊤
instance : MeasurableSingletonClass (Label I Z) := ⟨fun _ => trivial⟩

instance : Fintype (Label I Z) :=
  Fintype.ofInjective (fun w => (w.seen,w.value)) (by
    rintro ⟨s,x⟩ ⟨t,y⟩ h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    rfl)

def start (z : Z) : Label I Z := ⟨∅,fun _ => z⟩

def add (w : Label I Z) (i : I) (z : Z) : Label I Z :=
  ⟨insert i w.seen,Function.update w.value i z⟩

omit [Fintype I] [Fintype Z] in
theorem added (w : Label I Z) (i : I) (z : Z) :
    (w.add i z).seen.card ≤ w.seen.card + 1 := card_insert_le _ _

omit [Fintype I] [Fintype Z] in
theorem preserved (w : Label I Z) {i : I} (hi : i ∉ w.seen) (z : Z)
    {j : I} (hj : j ∈ w.seen) : (w.add i z).value j = w.value j :=
  Function.update_of_ne (ne_of_mem_of_not_mem hj hi) ..

abbrev State (I Z : Type) (F : Frame κ) (u r : ℝ) (X : Finset Site) :=
  Label I Z × Fiber F u r X

def used (w : State I Z F u r X) := w.1.seen.card

def keep (w : Label I Z) : Space F u r X →L[ℝ] N (State I Z F u r X) :=
  N.reindex (Prod.mk w) (measurable_const.prodMk measurable_id)

omit [Fintype I] [Fintype Z] [DecidableEq I] in
theorem keep_mem (w : Label I Z) {l : ℕ} (h : w.seen.card ≤ l) (x : Space F u r X) :
    keep w x ∈ grade used l := by
  intro f hf
  rw [keep,N.eval_reindex]
  exact (congrArg (N.eval _ x) (show N.pre (Prod.mk w) (measurable_const.prodMk measurable_id) f = 0 from
    Table.ext fun z => by rw [N.pre_apply]; exact hf _ h)).trans (map_zero _)

omit [Fintype I] [Fintype Z] [DecidableEq I] in
theorem keep_bound (w : Label I Z) (x : Space F u r X) :
    ‖keep w x‖ ≤ ‖x‖ := N.reindex_bound _ _ _

end Label

end Activation

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
