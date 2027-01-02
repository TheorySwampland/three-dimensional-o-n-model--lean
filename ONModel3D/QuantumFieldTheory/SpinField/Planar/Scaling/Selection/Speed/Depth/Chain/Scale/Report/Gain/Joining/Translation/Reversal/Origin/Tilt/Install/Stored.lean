module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Tilt.Install.Test

/-! The collected reading is separately tested in every one of the original moved and passive columns. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Mask.Install

open Finset Network Network.Flow Acceleration
open Scaling.Selection.Letter.Period.Magnetic
open Initial (Tested)
open Support (Space Fiber point)
open Start (includeCell)
open Mark.Tree (nodes)
open Precision.Circuit
open Shield.Frontier.Letter.Activation.Route.Trace
open Function (update_self update_of_ne)
open scoped Classical

variable {κ : Type} {G : Frame κ} {u u₀ v r : ℝ} {X V Y : Finset Site}
    {θ χ : Wide} (hr : 0 < r) (h₀ : r/2 ≤ u) (hu : u ≤ u₀)
    (hv : v ≤ r/2) (hA : 1 ≤ G.protect) (hs : r/2 < 1/2)
    (hV : V ⊆ X) (hY : Y ⊆ X) (hd : Disjoint Y V)
    (hg : u + v < r) (hχ : θ.val ≤ χ.val)
    (S : Table.Map (Fiber G u r X)) (T : Table.Map (Fiber G u₀ r X))
    (U : ↥V → Space G v r {0}) (q : ↥Y → Space G (r/2) r {0})
set_option maxHeartbeats 1100000
set_option maxRecDepth 4096
open Component.Splice (collect_tested)

theorem stored_active :
    Exterior.Separate (P := fun _ : ↥V => {0})
      (fun z => stored hr h₀ hA hs hY hχ S z q) (u := v) := by
  intro y i
  let B := fun j : ↥V => Start.move G v r j.val (y j)
  have he (z : Space G v r {0}) :
      (fun j : ↥V => Start.move G v r j.val (Function.update y i z j)) =
        Function.update B i (Start.move G v r i.val z) := by
    funext j
    by_cases h : j = i
    · subst j
      rw [update_self,update_self]
    rw [update_of_ne h,update_of_ne h]
  simp only [stored,he]
  exact reindex_tested _ _ (collect_tested B θ χ i (by simp) (Finset.nodup_toList univ)
    (payload hr h₀ hA hs hY hχ q) S)

theorem drop_tested {f : Space G u r X → ℝ} (hf : Tested f) :
    Tested (fun z => f (Start.drop G u r X hχ z)) := by
  obtain ⟨F,hF⟩ := hf
  obtain ⟨P,hP⟩ := Precision.Seed.Bare.Rooted.tested_drop hχ
    (L := (N.eval _).flip F) ⟨F,fun _ => rfl⟩
  exact ⟨P,fun z => (hF _).trans (hP z)⟩

theorem stored_passive :
    Exterior.Separate (P := fun _ : ↥Y => {0}) (stored hr h₀ hA hs hY hχ S U) := by
  intro y i
  let P := Component.Splice.collect θ χ (fun j => Start.move G v r j.val (U j)) (univ : Finset ↥V).toList S
  let L := ((N.eval _).flip P).comp (includeCell G r le_rfl hY)
  have hL : Tested L := Turn.tested_reindex _ _ (t := (N.eval _).flip P) ⟨P,fun _ => rfl⟩
  let d := Start.drop G (r/2) r {0} hχ
  have he (z : Space G (r/2) r {0}) (j : ↥Y) :
      d (Function.update y i z j) = Function.update (fun k => d (y k)) i (d z) j := by
    by_cases h : j = i
    · subst j
      rw [update_self,update_self]
    rw [update_of_ne h,update_of_ne h]
  change Tested (fun z => L ((Start.layout G hr h₀ Y.equivFin.symm).product θ hA hs
    (fun j => d (Function.update y i z (Y.equivFin.symm j)))))
  simp_rw [he]
  exact drop_tested hχ (layout_tested hr h₀ hA hs hL (fun k => d (y k)) i)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Mask.Install
end
