module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Tilt.Install.Entry

/-! Vary a single site in the original enumeration. The transported readout remains a normal test on that site. -/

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
theorem reindex_tested {I J : Type} [MeasurableSpace I] [MeasurableSpace J]
    (k : I → J) (hk : Measurable k) {f : N J → ℝ} (hf : Tested f) :
    Tested (fun z => f (N.reindex k hk z)) := by
  obtain ⟨F,hF⟩ := hf
  exact ⟨N.pre k hk F,fun z => hF _⟩

theorem layout_tested {L : Space G u r Y →L[ℝ] ℝ} (hL : Tested L)
    (q : ↥Y → Space G (r/2) r {0}) (i : ↥Y) :
    Tested (fun z => L ((Start.layout G hr h₀ Y.equivFin.symm).product θ hA hs
      (fun j => Function.update q i z (Y.equivFin.symm j)))) := by
  have he (z : Space G (r/2) r {0}) :
      (fun j => Function.update q i z (Y.equivFin.symm j)) =
        Function.update (fun j => q (Y.equivFin.symm j)) (Y.equivFin i) z := by
    funext j
    by_cases h : j = Y.equivFin i
    · subst j
      rw [Equiv.symm_apply_apply,update_self,update_self]
    rw [update_of_ne (mt Y.equivFin.symm_apply_eq.mp h),update_of_ne h]
  simp_rw [he]
  exact Turn.tested_slot _ θ hA hs hL (fun j => q (Y.equivFin.symm j)) (Y.equivFin i)

theorem value (x : ↥X → Space G (r/2) r {0}) :
    sectionMap hr h₀ hA hs θ S x = N.eval _
      ((Start.layout G hr h₀ X.equivFin.symm).product θ hA hs
        (fun j => x (X.equivFin.symm j))) S := rfl

set_option maxHeartbeats 4500000 in
theorem section_tested (x : ↥X → Space G (r/2) r {0}) (i : ↥X) :
    Tested (fun z => sectionMap hr h₀ hA hs θ S (Function.update x i z)) := by
  simp_rw [value (θ := θ) hr h₀ hA hs S]
  have hh : Tested ((N.eval (Fiber G u r X)).flip S) := ⟨S,fun _ => rfl⟩
  exact layout_tested (θ := θ) hr h₀ hA hs hh x i

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Mask.Install
end
