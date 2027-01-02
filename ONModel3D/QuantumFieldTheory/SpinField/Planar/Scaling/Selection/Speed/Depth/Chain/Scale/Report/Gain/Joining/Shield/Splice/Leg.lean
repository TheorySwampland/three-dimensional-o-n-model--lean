module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Splice.Point

/-! The full weighted coefficient of each existing leg agrees with the coefficient computed on its own input and its actual passive test. -/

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

open Contribution (chain point static row)
include H J h hs

theorem chain_eq (hi : i ∈ points w) (n j : ℕ) :
    chain A δ a j Q z n i = chain A δ a j P w n i := by
  have hiw := (mem_filter.mp hi).1
  have hiz : i ∈ points z :=
    mem_filter.mpr ⟨H.union.symm ▸ mem_union_left _ hiw,(mem_filter.mp hi).2⟩
  rw [chain,chain]
  refine sum_congr rfl fun b _ => ?_
  have hh := Occurrence.edit_added H.frame hs.fit H.localCarrier H.union h.margins hiw b.1 n
  have ht := J.link (Address.report G u δ r X i) (Address.report G u δ r U i) _ _
    (edit_supported (H.narrow hs) b.1 n H.localCarrier hi)
    (edit_supported (H.narrow hs) b.1 n H.ambient hiz) hh
  rw [Address.charge,Address.charge,ht,one_mul]
  rfl

include hS ha

theorem point_eq (hi : i ∈ points w) (j : ℕ) :
    point A δ a j Q z i = point A δ a j P w i := by
  have ht := J.link (Address.report G u δ r X i) (Address.report G u δ r U i) _ _
    H.localCarrier H.ambient H.union
  rw [point,point,ht,shell A h hs H J hS ha hi,one_mul,one_mul]

theorem static_eq (hi : i ∈ nodes w) (j : ℕ) :
    static A δ a j Q z i = static A δ a j P w i := by
  rw [static,static]
  refine congrArg₂ (· + ·) ?_ (sum_congr rfl fun l hl =>
    (seam A h hs H J hS ha hi (mem_range.mp hl) j).trans (one_mul _))
  by_cases hm : i.marks = 0
  · rw [ite_eq_left hm,ite_eq_left hm]
    exact point_eq A h hs H J hS ha (mem_filter.mpr ⟨hi,hm⟩) j
  rw [ite_eq_right hm,ite_eq_right hm]

theorem row_eq (hi : i ∈ nodes w) (n j : ℕ) :
    row A δ a j Q z n i = row A δ a j P w n i := by
  rw [row,row,static_eq A h hs H J hS ha hi j]
  by_cases hm : i.marks = 0
  · rw [ite_eq_left hm,ite_eq_left hm,
      chain_eq A h hs H J (mem_filter.mpr ⟨hi,hm⟩) n j]
  rw [ite_eq_right hm,ite_eq_right hm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Splice
end
