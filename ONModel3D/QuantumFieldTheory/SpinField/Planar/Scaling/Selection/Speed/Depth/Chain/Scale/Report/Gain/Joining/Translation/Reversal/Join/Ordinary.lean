module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Quiet.Fee
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Trace.Seam
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Activation.Decision
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Splice.Test

/-! When starting on the empty graph, the ordinary insertion is confined to one unreserved cell. Its terminal test only needs to agree there. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Splice

open Finset Network Network.Flow Network.Flow.Room Filter MeasureTheory
open Acceleration.Start.Transfer
open Acceleration.Start.Transfer.RealArc (Rates)
open Acceleration.Start
open Acceleration.Start.Local (site region)
open Acceleration.Support (Space Fiber Carrier point)
open Scaling.Selection.Letter.Period.Magnetic (N)
open Scaling.Selection.Letter.Period.Magnetic.Initial (Tested)
open Network.Flow.Mark.Tree (nodes)
open scoped NNReal Classical

variable {κ ι : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Nonempty κ] [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {F G : Frame κ} {T : Tuning κ} {η a θ χ : Wide}
    {r u v b K c : ℝ} {o : F.Tables} {g : G.Tables}
    {x : ℝ → Table.Map F.Tone} {y : ℝ → Table.Map G.Tone}
    {e : Acceleration.Start.Local.Repricing F G c η o g x y}
    {d : ℕ} {W : Values} {s : F.Solvable ι T d o W}
    {hK : 0 ≤ K} {hc : 1 ≤ c} {vel : ℝ → Fin d → ℝ} {M : Rates} {m : ℝ}
    (A : Seam.Full e s hK hc vel u r M m 0)
    (h : Ample G T K) (hs : Acceleration.Start.Contact.Setup G T u)
    (hb : Bulk.Size G u r b) (hw : η.val < θ.val)
    {X V Y : Finset Site} {ℓ : Filter ℝ} [ℓ.NeBot]
    (ha : η.val ≤ a.val)
    (hχ : θ.val < χ.val) (hu : r/2 ≤ u) (hg : u+v < r)
    (hgap : G.protect*b ≤ Cell.margin r u v)
    (hθ : a.val ≤ θ.val) (hV : V ⊆ X) (hy : Y ⊆ X)
    {w : Fiber G u r X} (h₀ : Carrier G u r Y w.val)
    {i j : ↥V} {l : List ↥V} {f : Table.Map (Fiber G u r X)}

local notation "Obs" => Table.Map (Fiber G u r X)
set_option maxHeartbeats 1400000

open Precision.Seed (Bare)
open Acceleration.Support (unit)
local notation "w₀" => unit G u r X
local notation "D₀" => Decision.measurable (Cell.choose r V) ∅ none

include ha hθ in
theorem ordinary_congr (k : ℕ) (P Q : Table.Map (Site × Fiber G u r X))
    (he : ∀ i ∈ X, i ∉ V → ∀ w : Fiber G u r X, Carrier G u r {i} w.val →
      P (i,w) = Q (i,w)) :
    N.eval _ ((A.bare h hs hb hw D₀ X).run a k w₀) P =
      N.eval _ ((A.bare h hs hb hw D₀ X).run a k w₀) Q := by
  have h₁ := Trace.onLegs_empty A h hs hw X a ha hθ k w₀ rfl
  have h₂ : (Trace.correction A hw X).run a k w₀ = 0 :=
    Trace.seam_silent A hw X a ha hθ k w₀ rfl
  rw [Trace.decomposed A h hs hb hw D₀ X]
  simp only [Bare.add,h₁,h₂,zero_add,add_zero]
  apply sub_eq_zero.mp
  rw [← map_sub,Trace.volumeRow,Bulk.kernel_eval _ _ _ _ _ _ _ ha]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [ae_restrict_mem (μ := volume) (Local.region_measurable r X)] with y hy
  have hx : site r y ∈ X := hy
  by_cases ht : ((unit G u r X).val,y) ∈ Bulk.domain G T ∩ (Cell.choose r V).cell ∅ none
  · have hn : site r y ∉ V := by
      intro h'
      have hi := (Cell.choose_iff (r := r) ∅ (unit G u r X).val y ⟨_,h'⟩).mpr ⟨rfl,notMem_empty _⟩
      have hz : (Cell.choose r V).pick ∅ ((unit G u r X).val,y) = none := ht.2
      rw [hz] at hi
      contradiction
    apply mul_eq_zero_of_right
    unfold Bulk.placed
    have hl := Bulk.law_coeff A.stage.bulk (NNReal.coe_pos.mp
      ((norm_nonneg (0:ℝ)).trans_lt A.stage.bulk_small)) (RealArc.bulk_law e s hc vel h hs hb) k
    refine hl.vanish (unit G u r ∅).property ht.1 ha _ (fun q hq => ?_)
    have ht' : Carrier G u r {site r y} q := hq
    rw [Shell.test_eq _ _ (ht'.enlarge le_rfl (singleton_subset_iff.mpr hx)),
      ← Table.eval_apply,map_sub,Table.eval_apply,Table.eval_apply,he _ hx hn _ ht',sub_self]
  unfold Decision.cell at ht
  rw [Bulk.weight,Set.indicator_of_notMem ht,zero_mul]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Splice
end
