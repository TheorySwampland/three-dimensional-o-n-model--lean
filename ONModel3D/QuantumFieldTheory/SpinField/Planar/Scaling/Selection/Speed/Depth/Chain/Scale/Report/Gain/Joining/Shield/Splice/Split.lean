module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Splice.Payment

/-! Additivity of the measured insertion over disjoint regions of integration, before any comparison of active or passive data. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Splice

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

open Acceleration.Start.Local (site)
open Network.Volume (Space)
open Transfer.Bulk (display)
open Transfer (amount)
variable {p : Flow.Family} {S : Set Space} {Y₀ : Site → Values}
variable (hS : Intrinsic.Sample e T t ℓ) (ha : a₀.val ≤ a.val)

variable {S₁ S₂ : Set Space}

include h hs hb hw ha

theorem volume_split (hm : MeasurableSet S) (h₁ : MeasurableSet S₁)
    (h₂ : MeasurableSet S₂) (he : S = S₁ ∪ S₂) (hd : Disjoint S₁ S₂)
    (w : Fiber G u r X) (P : Table.Map (Site × Fiber G u r X)) (j : ℕ) :
    Component.value (Trace.volumeRow A h hs hb hw (region_measurable hm) X) a j P w =
      Component.value (Trace.volumeRow A h hs hb hw (region_measurable h₁) X) a j P w +
      Component.value (Trace.volumeRow A h hs hb hw (region_measurable h₂) X) a j P w := by
  let R := A.stage.bulk.z j
  have hI {R₁ : Set Space} (hR₁ : MeasurableSet R₁) :
      IntegrableOn (fun y => Bulk.weight G T b a (regionSet R₁) w.val y *
        Bulk.placed R G T b a P w.val y) (region r X) :=
    N.integrable_pair (Bulk.integrable hb T a (region_measurable hR₁) w.val X)
      (Bulk.testMap T b a w.val P R)
  simp only [Component.value,Trace.volumeRow,Bulk.kernel_eval _ _ _ _ _ _ _ ha]
  rw [← mul_add,← integral_add (hI h₁) (hI h₂)]
  refine congrArg (_ * ·) (setIntegral_congr_fun (Local.region_measurable ..) fun y _ => ?_)
  rw [← add_mul]
  by_cases hy : y ∈ S₁
  · have hn := Set.disjoint_left.mp hd hy
    simp only [R,Bulk.weight,Set.indicator,Set.mem_inter_iff,regionSet,Set.mem_ofPred_eq,he,
      Set.mem_union,hy,hn,true_or,and_true,and_false,ite_false,add_zero]
  simp [R,Bulk.weight,Set.indicator,regionSet,he,hy]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Splice
end
