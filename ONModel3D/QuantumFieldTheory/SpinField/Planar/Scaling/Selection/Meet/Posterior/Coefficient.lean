module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Posterior.Block
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Trajectory.Row
import Mathlib.Tactic.Positivity

/-! Growth and operator estimates derived from the potential, the
posterior series and the zeroth order law at the next layer. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Posterior

open Asymptotics Real Filter Finset
open scoped Topology

open Trajectory
open ContinuousMultilinearMap

variable {ι E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {l : Filter ι}

theorem pull {p : ι → ℤ → FormalMultilinearSeries ℝ E G} (hp : Growth l p)
    (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] :
    Growth l (fun s i => (p s i).compContinuousLinearMap (potential E F)) := by
  intro k
  let c := ∏ _j : Fin k, ‖potential E F‖
  exact ((hp k).norm.mul (Mild.const l c)).mono (Eventually.of_forall fun s i =>
    (p s i k).norm_compContinuousLinearMap_le fun _ => potential E F)

theorem cross_bound {L : ι → ℤ → FormalMultilinearSeries ℝ E (F →L[ℝ] F)}
    (hL : Growth l L) (k : ℕ) : Mild l (fun s i => cross (L s i) k) := by
  let I := ContinuousLinearMap.id ℝ (F →L[ℝ] F)
  have h := ((Mild.const l ‖I‖).mul ((pull hL F) k).norm).mul (Mild.const l ‖future E F‖)
  exact h.mono (Eventually.of_forall fun s i => Path.Series.block_bound I rfl
    ((L s i).compContinuousLinearMap (potential E F) k) (future E F))

theorem read_bound {q : ι → ℤ → F} {L : ι → ℤ → FormalMultilinearSeries ℝ E (F →L[ℝ] F)}
    (hq : Mild l q) (hL : Growth l L) (k : ℕ) :
    Mild l (fun s i => (ContinuousLinearMap.apply ℝ F (q s (i+1))).compContinuousMultilinearMap
      ((L s i).compContinuousLinearMap (potential E F) k)) := by
  have he : Mild l (fun s i => ContinuousLinearMap.apply ℝ F (q s (i+1))) :=
    ((Mild.const l ‖(ContinuousLinearMap.apply ℝ F : F →L[ℝ] (F →L[ℝ] F) →L[ℝ] F)‖).mul
      hq.next.norm).mono (Eventually.of_forall fun s i =>
      (ContinuousLinearMap.apply ℝ F).le_opNorm (q s (i+1)))
  exact (he.norm.mul ((pull hL F) k).norm).mono (Eventually.of_forall fun s i =>
    (ContinuousLinearMap.apply ℝ F (q s (i+1))).norm_compContinuousMultilinearMap_le _)

/-- True unperturbed readings. The posterior at zero potential
maps the actual next law back to the current one. The base can vary
both along the visit filter and between successive layers. -/
structure Base (ι E F : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] where
  law : ι → ℤ → F
  forward : ι → ℤ → FormalMultilinearSeries ℝ E E
  posterior : ι → ℤ → FormalMultilinearSeries ℝ E (F →L[ℝ] F)
  centered : ∀ s i, forward s i 0 = 0
  exact : ∀ s i, baseline (posterior s i) (law s (i+1)) = law s i

namespace Base

variable (b : Base ι E F)

def currentRow (s : ι) (i : ℤ) :=
  left (b.forward s i) (b.posterior s i) (b.law s (i+1))

def nextRow (s : ι) (i : ℤ) := right (b.posterior s i)

def nonlinear (s : ι) (i : ℤ) :=
  update (b.forward s i) (b.posterior s i) (b.law s (i+1))

theorem zero (s : ι) (i : ℤ) : b.nonlinear s i 0 = 0 := rfl

theorem one (s : ι) (i : ℤ) : b.nonlinear s i 1 = 0 := rfl

theorem growth (h₀ : Mild l b.law) (h₁ : Growth l b.forward) (h₂ : Growth l b.posterior) :
    Growth l b.nonlinear := by
  intro k
  match k with
  | 0 => exact Mild.const l 0
  | 1 => exact Mild.const l 0
  | k+2 =>
    have hv := (pull h₁ F) (k+2)
    have hw := (read_bound h₀ h₂ (k+2)).add (cross_bound h₂ (k+1))
    refine (hv.norm.add hw.norm).mono (Eventually.of_forall fun s i => ?_)
    rw [nonlinear,update,opNorm_prod]
    exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))

end Base

theorem current_bound (A A' : E →L[ℝ] E) (B B' : E →L[ℝ] F) :
    ‖current A B - current A' B'‖ ≤ ‖A-A'‖ + ‖B-B'‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  change ‖(A x.1,B x.1 - x.2) - (A' x.1,B' x.1 - x.2)‖ ≤ _
  rw [Prod.mk_sub_mk,sub_sub_sub_cancel_right,Prod.norm_def,add_mul]
  have hx : ‖x.1‖ ≤ ‖x‖ := by rw [Prod.norm_def]; exact le_max_left _ _
  exact max_le (((A-A').le_opNorm_of_le hx).trans (le_add_of_nonneg_right (by positivity)))
    (((B-B').le_opNorm_of_le hx).trans (le_add_of_nonneg_left (by positivity)))

theorem next_bound (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (C C' : F →L[ℝ] F) :
    ‖nextLayer E C - nextLayer E C'‖ ≤ ‖C-C'‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro x
  change ‖(x.1,-C x.2) - (x.1,-C' x.2)‖ ≤ _
  rw [Prod.mk_sub_mk,sub_self,neg_sub_neg,Prod.norm_def,norm_zero,norm_sub_rev]
  have hx : ‖x.2‖ ≤ ‖x‖ := by rw [Prod.norm_def]; exact le_max_right _ _
  exact max_le (by positivity) ((C-C').le_opNorm_of_le hx)

/-- Only the three physical first variations must converge in
operator norm. The other degrees enter through their growth estimates. -/
theorem Base.close (b : Base ι E F) {A : E →L[ℝ] E} {B : E →L[ℝ] F} {C : F →L[ℝ] F}
    {s : ι} {S : Finset ℤ} {δ : ℝ}
    (h : ∀ i ∈ S, ‖C-baseline (b.posterior s i)‖ +
      (‖A-first (b.forward s i)‖ + ‖B-feedback (b.posterior s i) (b.law s (i+1))‖) ≤ δ) :
    Resolvent.Close S (current A B) (nextLayer E C) (b.currentRow s) (b.nextRow s) δ :=
  fun i hi => (add_le_add (next_bound E _ _) (current_bound _ _ _ _)).trans (h i hi)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Posterior
