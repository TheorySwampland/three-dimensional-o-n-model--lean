module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cell.Seam
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cell.Bulk
import Mathlib.Tactic.Linarith

/-! All coefficients of the exact untracked insertion in the fresh core are carried by its narrower enlargement. This includes derivatives of the genuine seam response. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Cell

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
open Trace.Component
open Network.Flow.Mark.Tree (nodes)
open Filter
open scoped Topology
variable {a : Wide} {ℓ : Filter ℝ} [ℓ.NeBot] {v₀ : ℝ} {i : Site}
  {w : Fiber G u r X} {P : Table.Map (Site × Fiber G u r X)}


variable (hg : u+v₀ < r) (hgap : G.protect * b ≤ margin r u v₀)
    (hD : MeasurableSet {p : Flow.Family × Network.Volume.Space | p.2 ∈ core r u v₀ i})
    {w₀ : Fiber G u r {i}} (h₀ : Carrier G v₀ r {i} w₀.val)
local notation "V₀" => v₀+3*margin r u v₀
include h hs hb hw hg hgap h₀

theorem narrow_bulk (ha : a₀.val ≤ a.val) (j : ℕ)
    (f : Table.Map (Site × Fiber G u r {i}))
    (hf : ∀ x (y : Fiber G u r {i}), Carrier G V₀ r {i} y.val → f (x,y) = 0) :
    N.eval _ ((Trace.volumeRow A h hs hb hw hD {i}).run a j w₀) f = 0 := by
  rw [Trace.volumeRow,Transfer.Bulk.kernel_eval _ _ _ _ _ _ _ ha]
  have h₁ := wide (room hs.fit hb).le hg
  have h₂ := small_setup hs (room hs.fit hb).le hg
  refine integral_eq_zero_of_ae (.of_forall fun y => ?_)
  by_cases hz : (w₀.val,y) ∈ Transfer.Bulk.domain G T ∩
      {p : Flow.Family × Network.Volume.Space | p.2 ∈ core r u v₀ i}
  · apply mul_eq_zero_of_right
    unfold Transfer.Bulk.placed
    have ht := thin h hs hb hgap h₀ hz.2 hz.1
    refine A.stage.bulk.vanish
      (NNReal.coe_pos.mp ((norm_nonneg t).trans_lt A.stage.bulk_small)) _ _ (fun z => ?_) j
    refine Transfer.action_support (p := Transfer.Bulk.point G T b a w₀.val y)
      h₂ hc ht ha _ _ _ _ _ ?_
    intro y' hy'
    rw [Transfer.Shell.test_eq f _ (hy'.enlarge h₁ (Subset.refl _))]
    exact hf _ _ hy'
  apply mul_eq_zero_of_left
  rw [Transfer.Bulk.weight,Set.indicator_of_notMem hz]

theorem support (hS : Intrinsic.Sample e T t ℓ) (ha : a₀.val ≤ a.val) (j : ℕ)
    (f : Table.Map (Fiber G u r {i}))
    (hf : ∀ y : Fiber G u r {i}, Carrier G V₀ r {i} y.val → f y = 0) :
    N.eval _ ((A.bare h hs hb hw hD {i}).run a j w₀)
      (N.pre Prod.snd measurable_snd f) = 0 := by
  let Q := N.pre (Prod.snd : Site × Fiber G u r {i} → _) measurable_snd f
  have hh (x) (y : Fiber G u r {i}) (hy : Carrier G V₀ r {i} y.val) : Q (x,y) = 0 :=
    (N.pre_apply ..).trans (hf y hy)
  have h₁ := wide (room hs.fit hb).le hg
  have h₂ : Carrier G V₀ r {i} w₀.val :=
    h₀.enlarge (by linarith only [margin_pos hg]) (Subset.refl _)
  rw [← Address.E_forget A h hs hb hw 0 hD {i}]
  change N.eval _ ((Address.E A h hs hb hw 0 hD {i}).run a j w₀) Q = _
  simp only [Address.E,Bare.add,map_add,_root_.add_apply,
    narrow_legs A h hs hw h₁ h₂ hh a j 0,narrow_bulk A h hs hb hw hg hgap hD h₀ ha j Q hh,
    narrow_seam A h hs hw h₁ h₂ hh hS ha j 0,add_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Cell
end
