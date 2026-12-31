module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Growth.Private.Inspection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Draw.Singleton

/-! The initial step has a single input position in the alphabet of whole
microscopic words. It requires no spatial regrouping of the trial. -/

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

open Meet.Taylor (table)
open Carrier.Balance (Image attach_mean)
open Joining.Projection (historyLaw costAt)
open Recovery.Layer.Band.Tree (child)
open History (Stage)

namespace Private

variable {D U : Type} [Fintype U] {r n R R' j L₀ : ℕ} {d E : ℝ}
    {e : Experiment B m}

variable [Nonempty B] [MeasurableSpace B] [MeasurableSingletonClass B]
    [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {ρ : Tier.Route B (Word B m)} {J : Word B m → Law U} {b : U → B}
    {G : Balance.Book (Word B m) U} {t : Carrier.Balance.Track B ρ J b G}
    {ι : Type} {l : Filter ι} {E₀ : ι → Experiment B m}
    {q : ℕ → Letters B} {hq : ∀ j S y, 0 < entries (q j) S y}
    {H : ℕ → Word B m → Law B} {s : List (Stage (Word B m × U))}
    {u : ∀ j, ℕ → (E₀ j).State → Site → U}

open History (single initial)

variable {o : ∀ j, Frame (E₀ j) (Word B m) U 0}
    {p : Letters (Word B m)} {hp : Trace.Strict p}
    {q₀ : Letters B} {h₀ : Trace.Strict q₀}

structure First (l : Filter ι) (E₀ : ι → Experiment B m)
    (o : ∀ j, Frame (E₀ j) (Word B m) U 0)
    (_t : Balance.Track B ρ J b G) (hp : Trace.Strict p) : Prop where
  cover : ∀ N, ∀ᶠ j in l, (o j).Full N
  law : ∀ n, Converges l E₀ (fun j => (o j).atBox n) (table p hp (box n))
  kernel : ∀ j z, (o j).kernel z = J ∘ single
  received : ∀ N, ∀ᶠ j in l, ∀ w (z : ↥(box N)),
    (E₀ j).read 0 w z.val = b ((o j).atom w z.val)

namespace First

variable (h : First l E₀ o t hp)

include h in
theorem aligned : Aligned l o hp (J ∘ single) :=
  ⟨h.cover,h.law,fun z w y => tendsto_const_nhds.congr fun j => by rw [h.kernel]⟩

include h in
theorem zero (hf : entries q₀ = Trace.outputTable p ρ.kernel) (N : ℕ) :
    Converges l E₀ (fun j => (E₀ j).view 0 N) (table q₀ h₀ (box N)) := by
  have hr := Tile.of_single hp h₀ hf
  have hi := Joining.Projection.reports hr (b := b) (K := J ∘ single)
    (fun w g => t.channel (single w) g) N
  have hu := (h.aligned.history N).image hi
  intro g hg
  refine (hu g hg).congr' ?_
  filter_upwards [h.received N] with j hj
  refine sum_congr rfl fun w _ => congrArg (_ * ·) (congrArg g ?_)
  exact funext fun z => (hj w z).symm

include h in
theorem inspected [l.NeBot]
    (hg : Guarded l o b (History.initial s) j L₀ d E) :
    Joining.Projection.Inspected hp (J ∘ single) b (History.initial s) j L₀ d E :=
  h.aligned.inspected hg

end First

end Private

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Growth
end
