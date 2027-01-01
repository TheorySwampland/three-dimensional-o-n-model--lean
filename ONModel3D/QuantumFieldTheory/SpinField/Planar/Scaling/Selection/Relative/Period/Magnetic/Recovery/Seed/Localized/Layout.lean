module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Localized.Cloud
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Full.Align
import Mathlib.Tactic.Linarith

/-! The central column and the independently sharpened satellite slots fit one layout. Each satellite may be reopened at the original enlarged scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed.Localized

open Network Network.Flow Network.Flow.Mark
open Speed.Depth.Radial.Magnetic.Word
open Critical (Spacing)
open QFTInfra.Foundation (Point radius)
open Filter Finset
open scoped Topology Classical

variable {A B : ℝ} {w : Family} {t u : Leg}

open Placement (Layout)
open Slot (scale scale_val scale_le_one scale_lattice Mass Room)
open UniqueCFT.Rigidity.Arc (Jet RealJet QuotientRing)
open Recovery.Local (multiply)
variable {κ : Type} {F : Network.Flow.Frame κ} {q : ℝ}
    {k n j l : ℕ} {x : Fin k → Point 2} {η : Wide}

structure Plan (F : Network.Flow.Frame κ) (q : ℝ) (x : Fin k → Point 2) (j l : ℕ) : Prop where
  positive : 0 < q
  upper : q < 1/2
  spread : Spread F x j
  covers : Covers F q x l

namespace Plan

variable (h : Plan F q x j l) (m : ℕ) (D : Finset (Fin k))

def depth (j m : ℕ) (D : Finset (Fin k)) (i : Fin k) := if i ∈ D then j + m else j

def lengths (F : Network.Flow.Frame κ) (j l m : ℕ) (D : Finset (Fin k)) : Fin (k+1) → Spacing :=
  Fin.cons (scale F l) (fun i => scale F l * scale F (depth j m D i))

def centers (F : Network.Flow.Frame κ) (x : Fin k → Point 2) (l : ℕ) : Fin (k+1) → Point 2 :=
  Fin.cons 0 (fun i => (scale F l).val • x i)

theorem depth_le (i : Fin k) : (scale F (depth j m D i)).val ≤ (scale F j).val := by
  rw [scale_val,scale_val]
  apply inv_anti₀ (pow_pos F.ratio.property _)
  exact pow_le_pow_right₀ F.ratio_ge (by unfold depth; split <;> omega)

include h

theorem tail_inside (i : Fin k) :
    ‖centers F x l i.succ‖ + (lengths F j l m D i.succ).val < q := by
  change ‖(scale F l).val • x i‖ +
    (scale F l).val * (scale F (depth j m D i)).val < _
  rw [norm_smul_of_nonneg (scale F l).property.le,← mul_add]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (scale_le_one F _)) (scale F l).property.le) (h.covers i)

theorem tail_center (i : Fin k) :
    (lengths F j l m D i.succ).val + (lengths F j l m D 0).val*q ≤
      ‖centers F x l i.succ - centers F x l 0‖ := by
  change (scale F l).val * (scale F (depth j m D i)).val + (scale F l).val*q ≤
    ‖(scale F l).val • x i - 0‖
  rw [sub_zero,norm_smul_of_nonneg (scale F l).property.le,← mul_add]
  exact mul_le_mul_of_nonneg_left (by
    rw [add_comm]
    exact (add_le_add h.upper.le (depth_le m D i)).trans (h.spread.centers i).le)
    (scale F l).property.le

theorem tail_apart (i t : Fin k) (hi : i ≠ t) :
    (lengths F j l m D i.succ).val + (lengths F j l m D t.succ).val*q ≤
      ‖centers F x l i.succ - centers F x l t.succ‖ := by
  change (scale F l).val * (scale F (depth j m D i)).val +
    (scale F l).val * (scale F (depth j m D t)).val * q ≤
    ‖(scale F l).val • x i - (scale F l).val • x t‖
  rw [← smul_sub,norm_smul_of_nonneg (scale F l).property.le,mul_assoc,← mul_add]
  apply mul_le_mul_of_nonneg_left _ (scale F l).property.le
  refine le_trans (add_le_add (depth_le m D i) ((mul_le_of_le_one_right
    (scale F _).property.le (show q ≤ 1 by linarith only [h.upper])).trans (depth_le m D t))) ?_
  rw [← two_mul]
  exact (h.spread.apart i t hi).le

def layout : Layout F q q (k+1) where
  center := centers F x l
  scale := lengths F j l m D
  small i := by
    cases i using Fin.cases with
    | zero => exact scale_le_one F l
    | succ i =>
      exact (mul_le_of_le_one_right (scale F l).property.le
        (scale_le_one F (depth j m D i))).trans (scale_le_one F l)
  period i := by
    cases i using Fin.cases with
    | zero => exact ⟨_,scale_lattice F l⟩
    | succ i =>
      change ∃ a : ℤ, (scale F l).val * (scale F (depth j m D i)).val = F.period^a
      rw [scale_lattice,scale_lattice,← zpow_add₀ F.period_pos.ne']
      exact ⟨_,rfl⟩
  inside i := by
    cases i using Fin.cases with
    | zero =>
      change ‖(0 : Point 2)‖ + (scale F l).val*q ≤ q
      rw [norm_zero,zero_add]
      exact mul_le_of_le_one_left h.positive.le (scale_le_one _ _)
    | succ i =>
      exact (add_le_add le_rfl (mul_le_of_le_one_right (lengths F j l m D i.succ).property.le
        (by linarith only [h.upper]))).trans (h.tail_inside m D i).le
  apart i t hi := by
    have hm (i) : (lengths F j l m D i).val * q ≤ (lengths F j l m D i).val :=
      mul_le_of_le_one_right (lengths F j l m D i).property.le (by linarith only [h.upper])
    cases i using Fin.cases with
    | zero =>
      cases t using Fin.cases with
      | zero => exact (hi rfl).elim
      | succ t =>
        rw [add_comm,norm_sub_rev]
        exact (add_le_add (hm t.succ) le_rfl).trans (h.tail_center m D t)
    | succ i =>
      refine (add_le_add (hm i.succ) le_rfl).trans ?_
      cases t using Fin.cases with
      | zero => exact h.tail_center m D i
      | succ t => exact h.tail_apart m D i t (fun he => hi (congrArg Fin.succ he))

theorem wide (i : Fin k) : Full.Open (h.layout m D) i.succ := by
  refine ⟨h.tail_inside m D i,fun t ht => ?_⟩
  cases t using Fin.cases with
  | zero => exact h.tail_center m D i
  | succ t => exact h.tail_apart m D i t (fun he => ht (congrArg Fin.succ he))

theorem aligned (i : Fin k) (hi : i ∉ D) :
    Full.Aligned (h.layout m D) (h.layout m (insert i D)) i.succ m := by
  constructor
  · rfl
  · intro t ht
    cases t using Fin.cases with
    | zero => rfl
    | succ t =>
      have he : t ≠ i := fun e => ht (congrArg Fin.succ e)
      simp only [layout,lengths,Fin.cons_succ,depth,mem_insert,he,false_or]
  change scale F l * scale F (depth j m (insert i D) i) =
    (scale F l * scale F (depth j m D i)) * scale F m
  simp only [depth,mem_insert_self,ite_true,ite_eq_right hi]
  refine Subtype.ext ?_
  change (scale F l).val * (scale F (j+m)).val =
    (scale F l).val * (scale F j).val * (scale F m).val
  simp only [scale_val,pow_add,mul_inv,mul_assoc]

end Plan

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed.Localized
end
