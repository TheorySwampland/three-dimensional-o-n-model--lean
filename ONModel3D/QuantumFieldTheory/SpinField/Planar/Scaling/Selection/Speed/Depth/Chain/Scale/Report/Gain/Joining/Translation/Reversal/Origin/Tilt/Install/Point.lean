module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Tilt.Install.Union

/-! On every pair of point inputs the exterior charge and the price of the collected table give the same full reading. -/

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
open Component.Splice (paid_install named_all)
open Direct.Stack (Symmetric)

variable (a : ↥V → Fiber G v r {0}) (b : ↥Y → Fiber G (r/2) r {0})

theorem payload_point :
    payload hr h₀ hA hs hY hχ (fun i => point χ (b i)) = point θ (anchor hr h₀ hY b) := by
  simp only [payload,Start.drop_point]
  rw [Support.Layout.product_point,Start.includeCell_point]
  rfl

theorem spread_point (i : ↥X) :
    spread hv χ (fun j => point χ (a j)) (fun j => point χ (b j)) i.val =
      point χ (combined hv a b i) := by
  rw [spread,combined]
  by_cases h : i.val ∈ V
  · rw [dite_eq_left h,dite_eq_left h,Start.includeCell_point]
    rfl
  rw [dite_eq_right h,dite_eq_right h,pad]
  split <;> rfl

theorem assembled_point :
    assembled hr h₀ hu hv hA hs T (fun i => point χ (a i)) (fun i => point χ (b i)) χ =
      N.eval _ (point χ (graph hr (h₀.trans hu) (combined hv a b (X := X)))) T := by
  simp only [assembled,spread_point hv a b]
  change N.eval _
    ((Start.layout G hr (h₀.trans hu) X.equivFin.symm).product χ hA hs
      (fun i => point χ (combined hv a b (X.equivFin.symm i)))) T = _
  rw [Support.Layout.product_point]
  rfl

include hV hd hg in
theorem point_eq (hT : Symmetric χ T)
    (he : ∀ z : Fiber G u r X, Slot.price G θ.val z.val * S z =
      Slot.price G χ.val z.val * T (Aperture.wide hu z)) :
    stored hr h₀ hA hs hY hχ S (fun i => point χ (a i)) (fun i => point χ (b i)) =
      assembled hr h₀ hu hv hA hs T (fun i => point χ (a i)) (fun i => point χ (b i)) χ := by
  rw [stored,payload_point,assembled_point]
  simp only [Start.move_point]
  simp only [point,map_smul,_root_.smul_apply,N.eval_dirac,smul_eq_mul]
  exact (paid_install (placed a) hr h₀ hg hV (by rw [named_all]; exact hd) hY
    (x := anchor hr h₀ hY b) (graph hr h₀ b).property hχ (Finset.nodup_toList univ) S).trans
      ((he _).trans (hT _ _ (installed_nodes hr h₀ hu hv hV hY hd hg a b)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Mask.Install
end
