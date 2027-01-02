module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Occurrence.Observe
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Occurrence.Halo
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Trace.Stage

/-! Compare one actual shell coefficient at two input words through their common real samples. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Occurrence

open Network Network.Flow Network.Flow.Room MeasureTheory
open Acceleration.Start.Transfer
open Acceleration.Start.Transfer.RealArc (Stage Rates)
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

open Acceleration.Start.Transfer.RealArc

include h hs in
theorem shell_term (hℓ : ℓ ≤ 𝓝[≠] 0)
    (hW : ∀ᶠ t' in ℓ, Diamond.Natural G u r U (Contact.raw F o a₀ x (t+t')))
    (ha : a₀.val ≤ a.val) (H : Match δ a o' k P Q)
    (hw' : Carrier G u r X w) (hz' : Carrier G u r U z)
    (he : nodes z = nodes w ∪ nodes o') (hi : i ∈ points w) (n : ℕ) :
    term δ a Q z i (position z i) (A.stage.shell.z n) =
      k * term δ a P w i (position w i) (A.stage.shell.z n) := by
  have hiw := (mem_filter.mp hi).1
  have hiz : i ∈ nodes z := he.symm ▸ mem_union_left _ hiw
  have hm := point hi
  have hl := point (w := z) (i := i) (mem_filter.mpr ⟨hiz,(mem_filter.mp hi).2⟩)
  have hh := (leg hiz).trans (leg hiw).symm
  have ht : Tendsto id ℓ (𝓝 (0:ℝ)) := hℓ.trans nhdsWithin_le_nhds
  have ht' : Tendsto (fun z => t+z) ℓ (𝓝 t) := by
    simpa only [add_zero,id_eq] using! (tendsto_const_nhds (x := t)).add ht
  refine coefficient hℓ A.stage.shell
    (NNReal.coe_pos.mp ((norm_nonneg t).trans_lt A.stage.shell_small)) ?_ n
  filter_upwards [hW,ht'.eventually A.local_read] with α hα h₀
  let p := Address.report G u δ r U i
  let p' := Address.report G u δ r X i
  let d' := column e s v (t+α)
  let A' := RealArc.matrix e s (t+α)
  let L' := sampled (RealArc.shrink s) a₀ x (t+α)
  let g' := sampled (RealArc.shell s) a₀ x (t+α)
  have hp := H.toSide.linked hs.fit (H.leg w hw' i hiw) c
  have hh' := halo H.toSide h hs hw' hz' he hm hl hh hα
    (H.symmetric.net hs.fit c p) hp a d' A' L' g'
  have h₁ := Shell.recover (p := (a,position w i,w)) h hs hK hc hw' hm ha
    h₀.1.1 (reads a P hc p') d' A' L' g'
  have h₂ := Shell.recover (p := (a,position z i,z)) h hs hK hc hz' hl ha
    h₀.1.1 (reads a Q hc p) d' A' L' g'
  refine h₂.trans (Eq.trans (congrArg (Transfer.amount c z * ·) hh') ?_)
  exact (H.toSide.restore hs.fit hw' hz' he hc k _).trans (congrArg (k * ·) h₁.symm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Occurrence
end
