module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Growth.Experiment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Terminal

/-! A full site records the fine descendants as well as the final letter.
On the open band only the final letter is required. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Growth

open Finset Filter Reference Carrier
open Joining.Shield.Frontier (Ordered)
open UniqueCFT.Report (Law)
open Recovery.Letter (Word)
open Recovery.Layer.Band.Tree (extent combine group)
open Carrier.Balance (batch weave tape tape_mean)
open scoped Classical Topology

variable {B : Type} [Fintype B] {m i k N : ℕ}

open Recovery.Layer.Band.Tree (child)

variable {e : Experiment B m} {P : Ports e.State}

def cropVisible {X : Type} (P : Ports X) (N : ℕ) : Ports X :=
  { P with visible := fun z x y => z ∈ box N → P.visible z x y }

theorem restrict_deep {X : Type} [Fintype X] {Q : Ports X} {p : X → ℝ}
    {w n : ℕ} {D : ℝ} (h : Deep p Q 0 w n D) (hn : n ≤ N) :
    Deep p (cropVisible Q N) 0 w n D := by
  intro C F G _ f a g ht
  refine h f a g ⟨ht.center,?_,ht.short,ht.long⟩
  intro x y he z hz
  have hv := (mem_sdiff.mp hz).1
  rw [Trace.window,Tier.move_zero] at hv
  exact ht.visible x y he z hz (Critical.Cut.box_subset hn hv)

theorem projects
    (hf : ∀ (z : ↥(box N)) x y, P.all z.val x y →
      ∀ d, e.read i x (child (extent m k) z.val d) = e.read i y (child (extent m k) z.val d))
    (hy : ∀ (z : ↥(box N)) x y, P.all z.val x y →
      e.read (i+k+1) x z.val = e.read (i+k+1) y z.val)
    (hv : ∀ (z : ↥(box N)) x y, e.read (i+k+1) x z.val = e.read (i+k+1) y z.val →
      P.visible z.val x y)
    (hk : ∀ (z : ↥(box N)) x y, P.kept z.val x y →
      e.read (i+k+1) x z.val = e.read (i+k+1) y z.val) :
    (cropVisible P N).Projects (Joining.Shield.coarse Prod.snd) (e.ends i k N) := by
  constructor
  · intro z x y hx hz
    exact Prod.ext (funext (hf ⟨z,hz⟩ x y hx)) (hy ⟨z,hz⟩ x y hx)
  · intro z x y h
    exact fun hz => hv ⟨z,hz⟩ x y (h hz)
  · intro z x y h hz
    exact hk ⟨z,hz⟩ x y h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Growth
end
