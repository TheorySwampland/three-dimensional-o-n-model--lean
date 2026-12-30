module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Ladder.Path.Channel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Ladder.Degrade.Stack

/-! Grouping selected words in a common enclosing cube. The
change of ternary depth commutes with drawing the next row, including
when all the underlying fine letters are fixed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder.Path

open MeasureTheory StatisticalMechanics
open Recovery.Letter (Word Sensor)
open Recovery.Layer.Band.Tree (grouped combine combine_assoc child child_child group grid)
open Carrier.Tier (coarse)
open UniqueCFT.Report (Law)
open Degrade (collect update)
open scoped Classical

variable {F A B X : Type} [Fintype A] [Fintype B]
    {g f n m l : ℕ} {K : Word F n → Law A} {J : Word F n → Law B}

def pull (h : n = m) (w : Word F m) : Word F n :=
  fun i => w ⟨i.val,h ▸ i.property⟩

def stack (h : combine g n = m) (K : Word F n → Law A) (w : Word F m) : Law (Word A g) :=
  collect g K (pull h w)

theorem Next.stack (p : Next K J) (h : combine g n = m) :
    Next (stack h K) (stack h J) := p.parallel fun w => group F g n (pull h w)

theorem advance [Nonempty A] (K : Word F n → Law A) (D : Word A 1 → Law B)
    (hf : f = combine g 1) (e : combine f n = m) (e' : combine g (combine 1 n) = m) :
    Next (stack e K) (stack e' (update K D)) := by
  subst f
  refine positive (collect g D) fun w => ?_
  unfold stack
  rw [collect,Degrade.collect_bind]
  refine congrArg Law.array (funext fun d => ?_)
  unfold update collect
  refine congrArg (fun p => p.bind D) (congrArg Law.array (funext fun b => ?_))
  refine congrArg K (funext fun a => ?_)
  refine congrArg w (Subtype.ext ?_)
  exact child_child d.val b a

theorem stack_read [Fintype F] (P : Sensor F 0 l) (K : Word F n → Law A)
    (h : combine g n = m) (σ : SpinConfiguration 2) (i : Site) :
    (coarse (grouped P m) (stack h K)).read σ i =
      (grouped (coarse (grouped P n) K) g).read σ i := by
  subst m
  let p (d : ↥(box (combine g n))) := P.read σ (child (combine g n) i d)
  change (Law.array p).bind (collect g K) = _
  rw [Degrade.collect_bind]
  refine congrArg Law.array (funext fun d => ?_)
  refine congrArg (fun q => q.bind K) (congrArg Law.array (funext fun a => ?_))
  exact congrArg (P.read σ) (child_child i d a).symm

def project (K : Word F n → Law A) (u : X → F) (x : Word X n) := K (fun d => u (x d))

theorem project_update (K : Word F n → Law A) (D : Word A g → Law B) (u : X → F) :
    project (update K D) u = update (project K u) D := rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder.Path
end
