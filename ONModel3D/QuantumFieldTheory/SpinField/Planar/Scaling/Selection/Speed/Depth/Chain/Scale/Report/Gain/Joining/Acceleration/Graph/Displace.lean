module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Graph.Dilation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Shift.Label
import Mathlib.Tactic.Abel

/-! Moving all marks and legs by the same vector translates the
resulting table. This commutes with every concentric cut, even
when the family has several nested chains. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Graph

open Network Network.Flow
open Network.Flow.Mark
open Network.Flow.Slot (ValidLocal)
open Critical (Spacing)
open Critical.Interaction (Kernel)
open QFTInfra.Foundation (Point radius)
open Mobius.Table (Kit tree run kids_eq zoom stretch)
open Diagram.Forest (subtree children child_subtree_card_lt)
open Finset
open scoped Classical

variable {κ : Type} [Fintype κ] {K : Kernel 2} {Δ A B u : ℝ} {k : Kit κ}
    {F : Frame κ} {w : Flow.Family}

open Letter.Period.Magnetic.Placement (shift translate center_shift last_shift hole_shift)
open Mobius.Table (mark zoom_zoom push_X)

theorem mark_shift (z c : Point 2) {R : ℝ} (hr : 0 < R) (X : Mobius.Table) :
    mark K Δ k (c+z) R (zoom Δ z 1 X) = zoom Δ z 1 (mark K Δ k c R X) := by
  rw [mark,mark,zoom_zoom Δ _ _ (inv_pos.mpr hr) one_pos,
    zoom_zoom Δ _ _ one_pos hr,mul_one,one_mul,one_smul,smul_add,add_comm z c]
  rw [show -(R⁻¹ • c + R⁻¹ • z) + R⁻¹ • z = -(R⁻¹ • c) by abel]

theorem run_shift (z c : Point 2) {R : ℝ} (hr : 0 < R) (hB : 0 < B) (n : ℕ) (X : Mobius.Table) :
    Mobius.Table.run K Δ k B (c+z) R n (zoom Δ z 1 X) = zoom Δ z 1 (Mobius.Table.run K Δ k B c R n X) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Mobius.Table.run,Mobius.Table.run,ih,mark_shift z c (mul_pos hr (pow_pos hB _))]

theorem displace (h : Fit F) (hw : Legal F.protect F.ratio.val w.2) (z : Point 2) :
    table K Δ k F (translate z w) = zoom Δ z 1 (table K Δ k F w) := by
  have hs (x y : Item) :
      Network.Flow.Within F.protect F.ratio.val (Letter.Period.Magnetic.Placement.shift z x) (Letter.Period.Magnetic.Placement.shift z y) ↔ Network.Flow.Within F.protect F.ratio.val x y := by
    simp only [Network.Flow.Within,center_shift,last_shift,hole_shift,add_sub_add_right_eq_sub]
  have hl : Legal F.protect F.ratio.val (translate z w).2 := by
    intro i j hij
    change Free _ _ (Letter.Period.Magnetic.Placement.shift z (w.2 i)) (Letter.Period.Magnetic.Placement.shift z (w.2 j))
    simpa only [Free,hs,Apart,center_shift,last_shift,add_sub_add_right_eq_sub] using hw hij
  have hi : Function.Injective (Letter.Period.Magnetic.Placement.shift z) := by
    refine Function.LeftInverse.injective (g := Letter.Period.Magnetic.Placement.shift (-z)) ?_
    rintro (x | x) <;> simp [Letter.Period.Magnetic.Placement.shift]
  have he := evaluates (K := K) (Δ := Δ) (k := k) h hl
  have hn : Tree.nodes (translate z w) = (Tree.nodes w).image (Letter.Period.Magnetic.Placement.shift z) := by
    rw [Tree.nodes,Tree.nodes,image_image]
    rfl
  rw [hn] at he
  refine he.unique ((evaluates h hw).image (zoom Δ z 1).toMonoidHom hi hs ?_) h.one F.ratio_ge
  rintro (x | ⟨v,r,n⟩) _ y
  · change fieldAt Δ (x.1+z,x.2) = zoom Δ z 1 (fieldAt Δ x)
    rw [fieldAt,fieldAt,map_smul,zoom,push_X,Real.one_rpow,one_smul,add_comm z x.1,
      MvPolynomial.C_1,one_mul]
  exact run_shift z v r.property F.ratio.property _ y

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Graph
end
