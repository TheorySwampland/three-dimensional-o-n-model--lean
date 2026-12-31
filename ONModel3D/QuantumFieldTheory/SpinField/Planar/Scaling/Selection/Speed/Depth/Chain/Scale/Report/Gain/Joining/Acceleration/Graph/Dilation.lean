module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Graph.Outer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Tree.Dilate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Change.Scene
import Mathlib.Tactic.Ring

/-! The table of a shrunken family is obtained by scaling its
entire polynomial. Adding an arm then amounts to repeated
application of the same linear cut-and-scale operator. -/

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

open Slot (scale shrinkBy arm)
open Mobius.Table (run_stretch push_X stretch_stretch)

theorem dilation (h : Fit F) (hw : Legal F.protect F.ratio.val w.2) (a : Spacing) :
    table K Δ k F (shrinkBy a w) = stretch Δ a.val (table K Δ k F w) := by
  have ht := evaluates (K := K) (Δ := Δ) (k := k) h (w := shrinkBy a w)
    ((legal_scale _ _).mpr hw)
  refine ht.unique ((evaluates h hw).dilate a (stretch Δ a.val).toMonoidHom ?_) h.one F.ratio_ge
  rintro (x | ⟨v,r,n⟩) y
  · change fieldAt Δ (a.val • x.1,a*x.2.1,x.2.2) = stretch Δ a.val (fieldAt Δ x)
    rw [fieldAt,fieldAt,map_smul,stretch,push_X,← MvPolynomial.smul_eq_C_mul,smul_smul]
    change (a.val * x.2.1.val)^Δ • _ = _
    rw [Real.mul_rpow a.property.le x.2.1.property.le,mul_comm (a.val^Δ)]
  exact run_stretch K Δ k F.ratio.property v a.property r.property (n+1) y

def unitStep (F : Frame κ) (Δ : ℝ) : Mobius.Table →ₗ[ℝ] Mobius.Table :=
  (stretch Δ F.ratio.val⁻¹).toLinearMap

def program (K : Kernel 2) (Δ : ℝ) (k : Kit κ) (F : Frame κ) (n : ℕ) :
    Mobius.Table →ₗ[ℝ] Mobius.Table :=
  (((unitStep F Δ).comp (cutter K Δ k))^n).comp (unitStep F Δ)

theorem program_succ (n : ℕ) (X : Mobius.Table) :
    program K Δ k F (n+1) X = unitStep F Δ (cutter K Δ k (program K Δ k F n X)) := by
  rw [program,pow_succ']
  rfl

theorem program_eq (n : ℕ) (X : Mobius.Table) :
    program K Δ k F n X = Mobius.Table.run K Δ k F.ratio.val 0 (scale F n).val n
      (stretch Δ (scale F (n+1)).val X) := by
  have hb := F.ratio.property
  have hp := inv_pos.mpr hb
  induction n with
  | zero =>
    rw [Mobius.Table.run,Slot.scale_val,pow_one,program,pow_zero]
    rfl
  | succ n ih =>
    rw [program_succ,Mobius.Table.run]
    have hr : (scale F (n+1)).val * F.ratio.val^n = F.ratio.val⁻¹ := by
      rw [Slot.scale_val,pow_succ,mul_inv,mul_right_comm,inv_mul_cancel₀ (pow_pos hb _).ne',one_mul]
    have he (j : ℕ) : (scale F (j+1)).val = F.ratio.val⁻¹ * (scale F j).val := by
      rw [Joint.Change.scale_step,mul_comm]
    rw [hr,he (n+1),← stretch_stretch Δ hp (scale F (n+1)).property]
    have hu := run_stretch K Δ k hb 0 hp (scale F n).property n
      (stretch Δ (scale F (n+1)).val X)
    rw [smul_zero,← he n,← ih] at hu
    rw [hu,mark_centered K Δ k hp]
    rfl

theorem program_arm (h : Fit F) (hu : u < 1/2) (hw : ValidLocal F u w) (n : ℕ) :
    table K Δ k F (arm F n w) = program K Δ k F n (table K Δ k F w) := by
  rw [wrap h hu hw,dilation h hw.1,program_eq]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Graph
end
