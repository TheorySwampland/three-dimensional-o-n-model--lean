module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Tile.Split
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Distance

/-! On a fine box with extra letters, attach one complete private
record per whole cell. Projecting to the cells yields the exact joint
table of the smaller box. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining

open Finset Reference
open Recovery.Letter (Word)
open Recovery.Layer.Band.Tree (combine group grid)
open Meet.Reading (project)
open Critical.Cut (box_subset)
open UniqueCFT.Report (Law)
open Carrier.Balance
open Real (log)
open scoped Classical

namespace Tile

variable {A B U Θ : Type} {m r n R R' : ℕ}

variable [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype U]
    {p : Letters A} {h : combine r m ≤ n}

open Meet.Taylor (table)

def experiment (h : combine r m ≤ n) (hp : ∀ S y, 0 < entries p S y)
    (K : Word A m → Law U) : Law (Sample A U n r) :=
  attach (table p hp (box n)) fun w => batch K (separate h w).1

theorem fine (h : combine r m ≤ n) (hp : ∀ S y, 0 < entries p S y)
    (K : Word A m → Law U) :
    Image (experiment h hp K) (table p hp (box n)) Prod.fst := by
  apply Image.of_mean
  intro g
  rw [experiment,attach_mean]
  exact congrArg (table p hp (box n)).mean (funext fun w =>
    (batch K (separate h w).1).mean_const (g w))

omit [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype U] in
theorem input_map (h : combine r m ≤ n) :
    (fun x : Word A n => (separate h x).1) = group A r m ∘ project (box_subset h) := rfl

omit [Fintype U] in
theorem input (h : combine r m ≤ n) (hp : ∀ S y, 0 < entries p S y) :
    Image (table p hp (box n)) (blockTable p hp m r) (fun x => (separate h x).1) := by
  have hf : Image (table p hp (box n)) (table p hp (box (combine r m)))
      (project (box_subset h)) := Image.of_mean fun g =>
    Trace.entries_project p (box_subset h) g
  rw [input_map]
  exact hf.comp (block_image p hp m r)

theorem both (h : combine r m ≤ n) (hp : ∀ S y, 0 < entries p S y)
    (K : Word A m → Law U) :
    Image (experiment h hp K) (tape (blockTable p hp m r) K) (fun x => (record h x).1) := by
  apply Image.of_mean
  intro g
  rw [experiment,attach_mean,tape_mean]
  exact (input h hp).mean (fun w => (batch K w).mean fun u => g (weave w u))

theorem likelihood (h : combine r m ≤ n) (hp : ∀ S y, 0 < entries p S y)
    (K : Word A m → Law U) (x : Sample A U n r) :
    log ((experiment h hp K).mass x) = log (entries p (box n) x.1) +
      ∑ i, log ((K ((record h x).1 i).1).mass ((record h x).1 i).2) := by
  change log (entries p (box n) x.1 * ∏ i, (K ((separate h x.1).1 i)).mass (x.2 i)) = _
  rw [Real.log_mul (hp _ _).ne' (Finset.prod_ne_zero_iff.mpr fun i _ =>
    ((K ((separate h x.1).1 i)).positive (x.2 i)).ne')]
  exact congrArg (_ + ·) (Real.log_prod (fun i _ => ((K ((separate h x.1).1 i)).positive (x.2 i)).ne'))

end Tile

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining
end
