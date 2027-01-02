module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Splice.Place
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cell.Share
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Component.Side
import Mathlib.Tactic.Linarith

/-! A common carrier for a single active letter and its old neighbor. Only the inserted letter uses the narrow radius in the original grid. -/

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

structure Stage (F : Frame κ) (u r : ℝ) (X U : Finset Site)
    (w z p : Flow.Family) (s r' : ℝ) (B C : Finset Site) : Prop where
  frame : Side F s r' B C p
  radius : s ≤ u
  home : ∀ y, Carrier F s r' B y → Carrier F u r X y
  part : X ⊆ U
  outer : Carrier F u r U p
  localCarrier : Carrier F s r' B w
  ambient : Carrier F s r' C z
  complete : Carrier F u r U z
  union : nodes z = nodes w ∪ nodes p

def thickness (r v : ℝ) := max (r/3) v

theorem narrow_stage (hr : 0 < r) (hu : r/2 ≤ u) (hu' : u ≤ 2*r/3) (hg : u+v < r)
    (hi : i ∉ X) (hX : X ⊆ U) (hi' : i ∈ U)
    (hw : Carrier F u r X w) (hs : Short F r w) (hp : Carrier F v r {i} p) :
    Stage F u r {i} U p (Flow.join w p) w (thickness r v) (r/12) {mark i}
      (insert (mark i) (sites r w)) := by
  have H := Cell.partition hr hu hg hi hX hi'
  have h₁ : thickness r v ≤ u :=
    max_le (by linarith only [hu,hr]) H.right
  have h₂ : Remote F (thickness r v) r {i} w := by
    intro x hx j hj
    rw [mem_singleton.mp hx]
    have hd := Cell.moat (v := v) hr hw hi _ hj
    unfold Cell.margin at hd
    rw [thickness,← max_add_add_right,max_lt_iff]
    constructor <;> linarith only [hd,hu',hg]
  have h₃ := (mark_carrier F (thickness r v) r i p).mpr
    (hp.enlarge (le_max_right ..) (Subset.refl _))
  have h₄ := hs.cover hr hw (show r/3 ≤ thickness r v from le_max_left ..)
  have h₅ := singleton_subset_iff.mpr (mem_insert_self (mark i) (sites r w))
  refine ⟨⟨h₅,(mark_remote ..).mpr h₂,hw.1⟩,h₁,
    fun y hy => ((mark_carrier ..).mp hy).enlarge h₁ (Subset.refl _),
    H.snd,hw.enlarge H.left H.fst,h₃,?_,Cell.together H hw hp,?_⟩
  · exact Acceleration.Support.joined
      (h₄.enlarge le_rfl (subset_insert ..)) (h₃.enlarge le_rfl h₅)
      (H.free ⟨w,hw⟩ ⟨p,hp⟩)
  rw [nodes_join,union_comm]

theorem active_stage (hr : 0 < r) (hu : r/2 ≤ u) (hg : u+v < r)
    (hi : i ∉ X) (hX : X ⊆ U) (hi' : i ∈ U)
    (hw : Carrier F u r X w) (hp : Carrier F v r {i} p) :
    Stage F u r U U w (Flow.join w p) p u r X U := by
  have H := Cell.partition hr hu hg hi hX hi'
  have he := Cell.together H hw hp
  exact ⟨⟨hX,Region.remote H hp,hp.1⟩,le_rfl,fun _ h => h.enlarge le_rfl hX,
    Subset.refl _,hp.enlarge H.right H.snd,hw,he,he,nodes_join ..⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Splice
end
