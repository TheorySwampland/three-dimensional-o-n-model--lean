module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Cluster.Packet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Support.Product
import Mathlib.Tactic.Linarith

/-! Combine the graphs of a separated family in their original physical coordinates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Stack

open Finset Filter Metric Network Network.Flow Acceleration
open Acceleration.Support (Fiber Space)
open Acceleration.Register (Packet support subset_support)
open Acceleration.Cluster (Scheme site)
open Scaling.Selection.Letter.Period.Magnetic (N)
open Scaling.Selection.Letter.Period.Magnetic.Placement (stack)
open scoped Classical Topology

variable {κ : Type} {F : Frame κ} {u r H δ : ℝ} {a m : ℕ}
    {X : Finset Site} {T : Finset (Finset Site)}
    (g : Scheme F u r H δ m a) (η : Wide) (h : Packet H T)

set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 160000

open Stress.Fixed.Construction.Mesh.Root (embed)
open Stress.Fixed.Construction.Mesh.Height (embed_norm)

def layout : Support.Layout F u u r r (site h) (support T) where
  center _ := 0
  scale _ := ⟨1,one_pos⟩
  small _ := le_rfl
  period _ := ⟨0,(zpow_zero _).symm⟩
  inside i x hx := ⟨x,subset_support (h.enumerate i).property hx,by simp⟩
  apart i j hij x hx y hy := by
    have hn : site h i ≠ site h j := fun he => hij (h.enumerate.injective (Subtype.ext he))
    have hd := h.apart _ (h.enumerate i).property _ (h.enumerate j).property hn x hx y hy
    change 1*u + 1*u ≤ ‖(1:ℝ) • (r • embed x) + 0 - ((1:ℝ) • (r • embed y) + 0)‖
    rw [one_mul,one_smul,one_smul,add_zero,add_zero,← smul_sub,← map_sub,
      norm_smul_of_nonneg g.geometry.step.le,embed_norm,← two_mul]
    exact g.geometry.margin.trans (mul_le_mul_of_nonneg_left hd.le g.geometry.step.le)

theorem cost : (layout g h).cost η.val = Real.exp η.val := by
  simp [Support.Layout.cost,layout]

theorem unchanged (w : Flow.Family) :
    Scaling.Selection.Letter.Period.Magnetic.Placement.place 0 ⟨1,one_pos⟩ w = w := by
  refine Sigma.ext rfl (heq_of_eq (funext fun i => ?_))
  change Scaling.Selection.Letter.Period.Magnetic.Placement.shift 0
    ((w.2 i).scale ⟨1,one_pos⟩) = w.2 i
  rw [Flow.scale_one]
  cases w.2 i with
  | inl x => exact congrArg Sum.inl (Prod.ext (add_zero _) rfl)
  | inr x => exact congrArg Sum.inr (Prod.ext (add_zero _) rfl)

theorem assemble (w : ∀ i, Fiber F u r (site h i)) :
    ((layout g h).assemble w).val = stack (fun i => (w i).val) :=
  congrArg stack (funext fun i => unchanged (w i).val)

theorem site_prod (f : Finset Site → ℝ) :
    ∏ i, f (site h i) = ∏ X ∈ T, f X := by
  rw [← prod_attach T f]
  exact Fintype.prod_equiv h.enumerate (fun i => f (site h i)) (fun X => f X.val) (fun _ => rfl)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Stack
end
