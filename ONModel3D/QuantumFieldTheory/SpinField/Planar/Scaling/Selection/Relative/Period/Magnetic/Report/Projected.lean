module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Report.Budget
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Report.Analytic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Bounded postcomposition includes an average over symmetries.
Account for inserting the scalar before using the residual bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Report

open Network Network.Flow
open Flow.Slot (Mass)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Packing (Grid)
open Finset
open scoped Classical

variable {κ A Θ : Type} [Fintype A] [Fintype Θ] {F : Frame κ} {u Δ σ : ℝ} {m : ℕ}
local notation "X" => Table.Map F.Tone
local notation "W" => Mass F u
local notation "Y" => (A → W)

variable {t C D M α : ℝ}

theorem Paired.project {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x y : E} (h : Paired t C x y) (ht : 0 ≤ t) {P : E →L[ℝ] E} (hP : ‖P‖ ≤ 1) :
    Paired t C (P x) (P y) :=
  (h.linear P).mono ht (mul_le_of_le_one_left h.nonneg hP)

theorem Paired.rescale {E : Type} [NormedAddCommGroup E]
    {x y : E} {s K : ℝ} (h : Paired s C x y) (hK : 1 ≤ K) (ht : s ≤ t*K) :
    Paired t (C*K) x y := by
  have he := le_mul_of_one_le_right h.nonneg hK
  refine ⟨h.left.trans he,h.right.trans he,h.diff.trans ?_⟩
  exact (mul_le_mul_of_nonneg_right ht h.nonneg).trans_eq (by ring)

def scalarSize (a r : ℝ) := |a|+r+1

theorem scalarSize_one {a r : ℝ} (hr : 0 ≤ r) : 1 ≤ scalarSize a r :=
  le_add_of_nonneg_left (add_nonneg (abs_nonneg _) hr)

theorem scalarSize_bound {a r s : ℝ} (hs : |s-a| ≤ r) : ‖s‖ ≤ scalarSize a r := by
  rw [Real.norm_eq_abs]
  unfold scalarSize
  linarith only [abs_sub_abs_le_abs_sub s a,hs]

namespace Step

variable (S : Step F u Δ σ m A Θ)
local notation "Sites" => Active m S.r

def observe := S.scalar S.op.base

def action (P : Y →L[ℝ] Y) (x : X) (U : Y) := P (S.update x U)

def first (P : Y →L[ℝ] Y) (s : ℝ) := P (S.leading S.op.base s)

def residual (P : Y →L[ℝ] Y) (U : Y) := P (S.collect false S.op.base (S.observe U,U))

theorem action_at (P : Y →L[ℝ] Y) (U : Y) :
    S.action P S.op.base U = S.first P (S.observe U) + S.residual P U := by
  rw [action,update,map_add]
  rfl

theorem analytic_action (P : Y →L[ℝ] Y) (U : Y) :
    AnalyticAt ℝ (fun p : X × Y => S.action P p.1 p.2) (S.op.base,U) :=
  (P.analyticAt _).comp (S.analytic_at U)

def factor := ‖S.observe‖ + 1

theorem factor_one : 1 ≤ S.factor := le_add_of_nonneg_left (norm_nonneg _)

theorem input_bound (U : Y) : ‖(S.observe U,U)‖ ≤ S.factor * ‖U‖ := by
  rw [Prod.norm_def,factor,add_mul,one_mul]
  exact max_le ((S.observe.le_opNorm U).trans (le_add_of_nonneg_right (norm_nonneg _)))
    (le_add_of_nonneg_left (by positivity))

def errorBound (D α M : ℝ) := S.bound D (S.factor*M) α * saving m σ * S.factor

variable {S} {P : (A → Mass F u) →L[ℝ] (A → Mass F u)} (h : S.Estimate D α)
    (hP : ‖P‖ ≤ 1)

include h hP

theorem Estimate.first {a r s t : ℝ} (hr : 0 ≤ r) (hs : |s-a| ≤ r) (ht : |t-a| ≤ r) :
    Paired |s-t| (S.bound D (scalarSize a r) α) (S.first P s) (S.first P t) := by
  have he := h.leading (scalarSize_one hr) (scalarSize_bound hs) (scalarSize_bound ht)
  rw [Real.norm_eq_abs] at he
  exact he.project (abs_nonneg _) hP

theorem Estimate.residual (hM : 1 ≤ M) {x y : Y} (hx : ‖x‖ ≤ M) (hy : ‖y‖ ≤ M) :
    Paired ‖x-y‖ (S.errorBound D α M) (S.residual P x) (S.residual P y) := by
  have hn (z : Y) (hz : ‖z‖ ≤ M) : ‖(S.observe z,z)‖ ≤ S.factor*M :=
    (S.input_bound _).trans (mul_le_mul_of_nonneg_left hz (zero_le_one.trans S.factor_one))
  have he := h.error (one_le_mul_of_one_le_of_one_le S.factor_one hM) (hn x hx) (hn y hy)
  refine (he.project (norm_nonneg _) hP).rescale S.factor_one ?_
  rw [Prod.mk_sub_mk,← map_sub,mul_comm]
  exact S.input_bound _

end Step
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Report
end
