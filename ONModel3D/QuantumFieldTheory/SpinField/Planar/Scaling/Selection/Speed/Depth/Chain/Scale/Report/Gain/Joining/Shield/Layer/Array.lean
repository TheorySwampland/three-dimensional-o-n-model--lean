module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer.Fill
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Independent

/-! The completion identity tensorizes exactly on a finite family
of cells. Under the mask the extra private tail and missing fine
letters are drawn independently given the mixed word. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer

open Finset
open Carrier.Tier (pairLaw)
open Carrier.Balance (attach attach_mean extendBy)
open UniqueCFT.Report (Law)
open scoped Classical

namespace Lottery

variable {F C E : Type} [Fintype F] [Fintype C] [Fintype E]
    [Nonempty F] [Nonempty C] (p : Law F) (K : F → Law C) (J : C → Law E)
open Experiment (Independent)
open Carrier.Balance (Image)
variable {I : Type} [Fintype I] [DecidableEq I]
    (P : I → Law F) (d : I → Bool)

def mixed := Law.array fun i => pairLaw (d i) (P i) ((P i).bind K)

def extra (x : I → F × C) := Law.array fun i => tail K J (d i) (x i)

def missing (x : I → F × C) := Law.array fun i => (P i).posterior K (x i).2

def full := Law.array fun i => attach (P i) (extendBy K J)

def generate := attach (mixed K P d) fun x => (extra K J d x).pair (missing K P x)

def merge (z : (I → F × C) × (I → C × E) × (I → F)) (i : I) :=
  complete (d i) (z.1 i) (z.2.1 i) (z.2.2 i)

theorem image : Image (generate K J P d) (full K J P) (merge d) := by
  apply Independent.image
  intro g
  rw [generate,attach_mean]
  let u (i : I) (x : F × C) (y : C × E) (z : F) := g i (complete (d i) x y z)
  have hz (x : I → F × C) (y : I → C × E) :
      (missing K P x).mean (fun z => ∏ i, g i (merge d (x,y,z) i)) =
        ∏ i, ((P i).posterior K (x i).2).mean (u i (x i) (y i)) :=
    Law.array_factor _ (fun i => u i (x i) (y i))
  have hy (x : I → F × C) : ((extra K J d x).pair (missing K P x)).mean
      (fun w => ∏ i, g i (merge d (x,w) i)) =
      ∏ i, (tail K J (d i) (x i)).mean
        (fun y => ((P i).posterior K (x i).2).mean (u i (x i) y)) := by
    rw [Law.pair_mean]
    simp_rw [hz]
    exact Law.array_factor _ (fun i y => ((P i).posterior K (x i).2).mean (u i (x i) y))
  simp_rw [hy]
  refine (Law.array_factor _ (fun i x => (tail K J (d i) x).mean
    (fun y => ((P i).posterior K x.2).mean (u i x y)))).trans ?_
  exact prod_congr rfl fun i _ => recover (P i) K J (d i) (g i)

theorem array_mean (f : (I → F × C × E) → ℝ) :
    (mixed K P d).mean (fun x => (extra K J d x).mean fun y =>
      (missing K P x).mean fun z => f (merge d (x,y,z))) =
      (full K J P).mean f := by
  have h := (image K J P d).mean f
  simp only [generate,attach_mean,Law.pair_mean] at h
  exact h

end Lottery

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer
end
