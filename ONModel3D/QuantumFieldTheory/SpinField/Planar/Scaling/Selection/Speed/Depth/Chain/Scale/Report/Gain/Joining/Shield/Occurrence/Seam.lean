module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Occurrence.Shell
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Opening.Interior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Intrinsic.Sample

/-! Every coefficient of the real seam motor carries the common exterior factor. The comparison is on sampled real values before the use of uniqueness. -/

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

include h hs in
theorem seam_term (hS : Intrinsic.Sample e T t ℓ)
    (ha : a₀.val ≤ a.val) (H : Match δ a o' k P Q)
    (hw' : Carrier G u r X w) (hz' : Carrier G u r U z)
    (he : nodes z = nodes w ∪ nodes o') (hi : i ∈ nodes w) (hl : l < i.marks) (n : ℕ) :
    term δ a Q z i (number z i l) (A.expansion.z n) =
      k * term δ a P w i (number w i l) (A.expansion.z n) := by
  have hh := Opening.common H.toSide hs.fit hw' hz' he a hi hl
  have ht : Tendsto id ℓ (𝓝 (0:ℝ)) := hS.punctured.trans nhdsWithin_le_nhds
  have ht' : Tendsto (fun z => t+z) ℓ (𝓝 t) := by
    simpa only [add_zero,id_eq] using! (tendsto_const_nhds (x := t)).add ht
  refine coefficient hS.punctured A.expansion A.positive ?_ n
  filter_upwards [hS.eventually,ht'.eventually A.local_read] with α hα h₀
  let p := Address.report G u δ r U i
  let p' := Address.report G u δ r X i
  have hM := Intrinsic.material s hS.fit hS.placement hS.ample hα
  have hp := H.toSide.linked hs.fit (H.leg w hw' i hi) c
  have hh' := hh.total hs hp hS.aligned hM e v h rfl (H.symmetric.net hs.fit c p)
  have h₁ := h₀.2 (p := (a,number w i l,w)) hw' hh.old ha _ _ (reads a P hc p')
  have h₂ := h₀.2 (p := (a,number z i l,z)) hz' hh.new ha _ _ (reads a Q hc p)
  refine h₂.trans (Eq.trans (congrArg (Transfer.amount c z * ·) hh') ?_)
  exact (H.toSide.restore hs.fit hw' hz' he hc k _).trans (congrArg (k * ·) h₁.symm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Occurrence
end
