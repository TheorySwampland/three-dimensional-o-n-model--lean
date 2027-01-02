module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Contribution.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Occurrence.Seam

/-! The remote factor follows each old item separately, including every coefficient of the discounted endpoint replacement. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Contribution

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
open Occurrence (position number)
open Address (report)
open Transfer.RealArc

variable {j : ℕ}

variable (H : Match δ a o' k P Q)
    (hw' : Carrier G u r X w) (hz' : Carrier G u r U z)
    (he : nodes z = nodes w ∪ nodes o')
include H hw' hz' he h hs

theorem chain_link (hi : i ∈ points w) (n j : ℕ) :
    chain A δ a j Q z n i = k * chain A δ a j P w n i := by
  have hiw := (mem_filter.mp hi).1
  have hiz : i ∈ points z := mem_filter.mpr ⟨he.symm ▸ mem_union_left _ hiw,(mem_filter.mp hi).2⟩
  rw [chain,chain,mul_sum]
  refine sum_congr rfl fun b _ => ?_
  have hh := Occurrence.edit_added H.toSide hs.fit hw' he h.margins hiw b.1 n
  have ht := H.leg w hw' i hiw _ _ (edit_supported hs b.1 n hw' hi)
    (edit_supported hs b.1 n hz' hiz) hh
  rw [Address.charge,Address.charge,ht,mul_left_comm k]
  rfl

variable (hS : Intrinsic.Sample e T t ℓ) (ha : a₀.val ≤ a.val)
include hS ha

theorem point_link (hi : i ∈ points w) (j : ℕ) :
    point A δ a j Q z i = k * point A δ a j P w i := by
  have ht := H.leg w hw' i (mem_filter.mp hi).1 _ _ hw' hz' he
  rw [point,point,ht,Occurrence.shell_term A h hs hS.punctured
    (hS.natural u r U) ha H hw' hz' he hi,mul_add,mul_left_comm]

theorem static_link (hi : i ∈ nodes w) (j : ℕ) :
    static A δ a j Q z i = k * static A δ a j P w i := by
  rw [static,static,mul_add,mul_sum]
  refine congrArg₂ (· + ·) ?_ (sum_congr rfl fun l hl =>
    Occurrence.seam_term A h hs hS ha H hw' hz' he hi (mem_range.mp hl) j)
  by_cases hm : i.marks = 0
  · rw [ite_eq_left hm,ite_eq_left hm]
    exact point_link A h hs H hw' hz' he hS ha (mem_filter.mpr ⟨hi,hm⟩) j
  rw [ite_eq_right hm,ite_eq_right hm,mul_zero]

theorem row_link (hi : i ∈ nodes w) (n j : ℕ) :
    row A δ a j Q z n i = k * row A δ a j P w n i := by
  rw [row,row,mul_add,static_link A h hs H hw' hz' he hS ha hi j]
  refine congrArg₂ (· + ·) ?_ (by rw [mul_ite,mul_zero])
  by_cases hm : i.marks = 0
  · rw [ite_eq_left hm,ite_eq_left hm]
    exact chain_link A h hs H hw' hz' he (mem_filter.mpr ⟨hi,hm⟩) n j
  rw [ite_eq_right hm,ite_eq_right hm,mul_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Contribution
end
