module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cell.Exchange
import Mathlib.Tactic.Ring

/-! Restrict the bulk display to a measurable set of positions, independent of the diagram carried into the step. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Splice

open MeasureTheory Finset Network Network.Flow
open Network.Flow.Mark.Tree (nodes nodes_join mem_nodes)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Acceleration.Support (Carrier Fiber)
open Acceleration.Start
open Acceleration.Start.Local (site)
open scoped Classical

variable {κ : Type} {F G : Frame κ} {T : Tuning κ}
    {u r v b K s r' : ℝ} {X U B C : Finset Site} {i : Site} {j : Item}
    {w z p : Flow.Family}

open Network.Volume (Space)
open Transfer (Values)
open Transfer.Bulk (display)
open Acceleration.Start.Local (region)
variable {S : Set Space} {W : Values} {Q : Site → Values}

def regionSet (S : Set Space) : Set (Flow.Family × Space) :=
  {p | p.2 ∈ S}

theorem region_measurable (hS : MeasurableSet S) : MeasurableSet (regionSet S) :=
  hS.preimage measurable_snd

theorem display_region (F : Frame κ) (T : Tuning κ) (b r : ℝ)
    (W : Values) (Q : Site → Values) (d : Transfer.Vector F) (D : Transfer.Dual F)
    (L : Table.Map ℕ) (w : Flow.Family) (S : Set Space) :
    display F T b r (regionSet S) W Q d D L w =
      S.indicator (display F T b r Set.univ W Q d D L w) := by
  funext y
  simp only [display,Set.inter_univ,Set.indicator,Set.mem_inter_iff,regionSet,Set.mem_ofPred_eq]
  split_ifs <;> first | rfl | tauto

theorem region_integral (hS : MeasurableSet S)
    (hX : ∀ y ∈ S, y ∈ region r U ↔ y ∈ region r X)
    (W : Values) (Q P : Site → Values)
    (d : Transfer.Vector F) (D : Transfer.Dual F) (L : Table.Map ℕ)
    (h : ∀ y ∈ S, site r y ∈ U → display F T b r Set.univ W Q d D L z y =
      display F T b r Set.univ W P d D L w y) :
    (∫ y in region r U, display F T b r (regionSet S) W Q d D L z y) =
      ∫ y in region r X, display F T b r (regionSet S) W P d D L w y := by
  have he : region r U ∩ S = region r X ∩ S := by
    ext y
    simp only [Set.mem_inter_iff]
    exact ⟨fun a => ⟨(hX _ a.2).mp a.1,a.2⟩,fun a => ⟨(hX _ a.2).mpr a.1,a.2⟩⟩
  rw [display_region,display_region,setIntegral_indicator hS,setIntegral_indicator hS,← he]
  exact setIntegral_congr_fun ((Local.region_measurable ..).inter hS)
    fun y hy => h y hy.2 hy.1

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Splice
end
