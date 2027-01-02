module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Splice.Link
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Merge.Double

/-! Only the scalar comparison uses the auxiliary grid. Both kernels are evaluated on the original supports. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Splice

open Network Network.Flow Network.Flow.Room MeasureTheory
open Acceleration.Start.Transfer
open Acceleration.Start.Transfer.RealArc (Rates)
open Acceleration.Start
open Finset
open scoped NNReal Classical

variable {κ : Type} {F G : Frame κ} {T : Tuning κ} {a₀ θ : Wide}
    {r u K c : ℝ} {o : F.Tables} {g : G.Tables}
    {x : ℝ → Table.Map F.Tone} {y : ℝ → Table.Map G.Tone}
    {e : Acceleration.Start.Local.Repricing F G c a₀ o g x y}
    {ι : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Nonempty κ] [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {d : ℕ} {W : Values} {s : F.Solvable ι T d o W}
    {hK : 0 ≤ K} {hc : 1 ≤ c} {v : ℝ → Fin d → ℝ}
    {b t : ℝ} {M : Rates} {m₁ : ℝ}

variable {I Z : Type} [Fintype I] [DecidableEq I] [Fintype Z]
    (A : Seam.Full e s hK hc v u r M m₁ t)
    (h : Ample G T K) (hs : Acceleration.Start.Contact.Setup G T u) (hb : Bulk.Size G u r b)
    (hw : a₀.val < θ.val)

variable {X V Y : Finset Site} {D : Set (Flow.Family × Network.Volume.Space)}
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Support (Fiber Carrier)
open Precision.Seed (Bare Mark)
set_option maxHeartbeats 800000

open Filter
open Acceleration.Start.Local (region)
open Network.Flow.Mark.Tree (nodes)
open scoped Topology
variable {a : Wide} {ℓ : Filter ℝ} [ℓ.NeBot] {U : Finset Site}
  {P : Table.Map (Site × Fiber G u r X)} {Q : Table.Map (Site × Fiber G u r U)}
  {k δ : ℝ} {o' : Flow.Family} {D' : Set (Flow.Family × Network.Volume.Space)}
variable {i : Item} {w z : Flow.Family} {m l n : ℕ}
open Occurrence (position number)
open Address (report)
open Transfer.RealArc

variable {j : ℕ}
variable {s₀ r' : ℝ} {B C : Finset Site}
    (H : Splice.Stage G u r X U w z o' s₀ r' B C)
    (J : Splice.Test s₀ r' B C a o' P Q)
    (hS : Intrinsic.Sample e T t ℓ) (ha : a₀.val ≤ a.val)

open Occurrence (term)
include h hs H J hS ha

theorem shell (hi : i ∈ points w) (n : ℕ) :
    term δ a Q z i (position z i) (A.stage.shell.z n) =
      1 * term δ a P w i (position w i) (A.stage.shell.z n) := by
  have hiw := (mem_filter.mp hi).1
  have hiz : i ∈ nodes z := H.union.symm ▸ mem_union_left _ hiw
  have hm := Occurrence.point hi
  have hl := Occurrence.point (w := z) (i := i) (mem_filter.mpr ⟨hiz,(mem_filter.mp hi).2⟩)
  have hh := (Occurrence.leg hiz).trans (Occurrence.leg hiw).symm
  have ht : Tendsto id ℓ (𝓝 (0:ℝ)) := hS.punctured.trans nhdsWithin_le_nhds
  have ht' : Tendsto (fun z => t+z) ℓ (𝓝 t) := by
    simpa only [add_zero,id_eq] using! (tendsto_const_nhds (x := t)).add ht
  refine Occurrence.coefficient hS.punctured A.stage.shell
    (NNReal.coe_pos.mp ((norm_nonneg t).trans_lt A.stage.shell_small)) ?_ n
  filter_upwards [hS.natural s₀ r' C,ht'.eventually A.local_read] with α hα h₀
  let p := Address.report G u δ r U i
  let p' := Address.report G u δ r X i
  let d' := column e s v (t+α)
  let A' := RealArc.matrix e s (t+α)
  let L' := sampled (RealArc.shrink s) a₀ x (t+α)
  let g' := sampled (RealArc.shell s) a₀ x (t+α)
  have hp := J.linked H.frame hs.fit p' p c
  have hh' := Occurrence.halo H.frame h (H.narrow hs) H.localCarrier H.ambient H.union hm hl hh hα
    (J.net hs.fit c p) hp a d' A' L' g'
  have h₁ := Shell.recover (p := (a,position w i,w)) h hs hK hc H.toCarrier hm ha
    h₀.1.1 (Occurrence.reads a P hc p') d' A' L' g'
  have h₂ := Shell.recover (p := (a,position z i,z)) h hs hK hc H.complete hl ha
    h₀.1.1 (Occurrence.reads a Q hc p) d' A' L' g'
  refine h₂.trans (Eq.trans (congrArg (Transfer.amount c z * ·) hh') ?_)
  exact (H.frame.restore hs.fit H.localCarrier H.ambient H.union hc 1 _).trans (congrArg ((1:ℝ) * ·) h₁.symm)

theorem seam (hi : i ∈ nodes w) (hl : l < i.marks) (n : ℕ) :
    term δ a Q z i (number z i l) (A.expansion.z n) =
      1 * term δ a P w i (number w i l) (A.expansion.z n) := by
  have hh := Opening.common H.frame hs.fit H.localCarrier H.ambient H.union a hi hl
  have ht : Tendsto id ℓ (𝓝 (0:ℝ)) := hS.punctured.trans nhdsWithin_le_nhds
  have ht' : Tendsto (fun z => t+z) ℓ (𝓝 t) := by
    simpa only [add_zero,id_eq] using! (tendsto_const_nhds (x := t)).add ht
  refine Occurrence.coefficient hS.punctured A.expansion A.positive ?_ n
  filter_upwards [hS.eventually,ht'.eventually A.local_read] with α hα h₀
  let p := Address.report G u δ r U i
  let p' := Address.report G u δ r X i
  have hM := Intrinsic.material s hS.fit hS.placement hS.ample hα
  have hp := J.linked H.frame hs.fit p' p c
  have hh' := hh.total (H.narrow hs) hp hS.aligned hM e v h rfl (J.net hs.fit c p)
  have h₁ := h₀.2 (p := (a,number w i l,w)) H.toCarrier hh.old ha _ _ (Occurrence.reads a P hc p')
  have h₂ := h₀.2 (p := (a,number z i l,z)) H.complete hh.new ha _ _ (Occurrence.reads a Q hc p)
  refine h₂.trans (Eq.trans (congrArg (Transfer.amount c z * ·) hh') ?_)
  exact (H.frame.restore hs.fit H.localCarrier H.ambient H.union hc 1 _).trans (congrArg ((1:ℝ) * ·) h₁.symm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Splice
end
