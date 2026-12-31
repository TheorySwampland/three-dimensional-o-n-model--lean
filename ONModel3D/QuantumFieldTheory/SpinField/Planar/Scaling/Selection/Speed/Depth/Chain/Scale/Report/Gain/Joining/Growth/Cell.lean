module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Growth.Experiment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Draw.Retarget

/-! Attach each complete private atom to its actual ordered coordinate.
The output law is exactly the corrected rule, including at the inactive sites. -/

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

open Carrier.Balance (Image)
open Recovery.Layer.Band.Tree (child)
variable [Nonempty B] [MeasurableSpace B] [MeasurableSingletonClass B]
    {U : Type} [Fintype U] [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {r : Tier.Route B (Word B m)} {J : Word B m → Law U} {b : U → B}
    {G : Balance.Book (Word B m) U} (t : Carrier.Balance.Track B r J b G)
    (e : Experiment B m)

def source (i : ℕ) (z : Site) (w : e.State) : Word B m :=
  fun d => e.read i w (child m z d)

/-- At one parent site a private word retains the entire corrected draw. -/
structure Cell (t : Carrier.Balance.Track B r J b G) (e : Experiment B m) (i : ℕ) (z : Site) where
  index : e.index
  level : e.book.level index = e.level i
  atom : e.localType index → U
  output : ∀ w, e.read (i+1) w z = b (atom (w index))
  distribution : ∀ σ w, Image (e.book.kernel index σ w)
    (History.retarget t (e.rules i z) (source e i z w)) atom

variable {t e}

theorem full_of_cells (c : ∀ z : ↥(box N), Cell t e i z.val)
    (hc : Function.Injective (fun z => (c z).index)) : e.full i N := by
  refine ⟨⟨⟨_,hc⟩,fun z => (c z).level,fun z x => b ((c z).atom x),
    fun w z => (c z).output w,?_,?_⟩⟩
  · intro σ w z f
    exact (((c z).distribution σ w).mean (f ∘ b)).trans
      (History.retarget_mean t (e.rules i z.val) (source e i z.val w) f)
  intro x y h
  unfold panel layer
  rw [e.past i x y h]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Growth
end
