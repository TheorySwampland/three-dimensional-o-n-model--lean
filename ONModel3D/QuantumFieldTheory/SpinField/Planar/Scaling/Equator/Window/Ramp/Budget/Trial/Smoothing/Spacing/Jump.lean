module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Spacing.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Average
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Basic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Shift
import Mathlib.Tactic.Linarith

/-! Translate a local reading along a lattice vector. Its repeated
difference enlarges the support by at most one displacement per
step and preserves the sum bound up to a factor of two per step. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Spacing

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open NonGaussian (betaChi)
open NonGaussian.Qualification (amplitude amplitude_pos)
open Stress.Fixed
open Stress.Fixed.Shell (mirror mirror_nonneg)
open Plan.Scale (State Growth)
open Stress.Fixed.Construction (prediction_le_integral freeCube)
open Stress.Fixed.Construction.Displacement (InBox inBox_bounded)
open Finset

variable {ν : State} {r s b n k h l : ℕ} {B C α : ℝ} {u : Site}
    {ι : Type} [Fintype ι] {X : ι → Observable}

def jump (u : Site) : ℕ → Observable → Observable
  | 0, F => F
  | b+1, F => (jump u b F ∘ shift u) - jump u b F

theorem continuous_jump {F : Observable} (h : Continuous F) (b : ℕ) (u : Site) :
    Continuous (jump u b F) := by
  induction b with
  | zero => exact h
  | succ b ih => exact (ih.comp (continuous_shift u)).sub ih

theorem jump_support {F : Observable} (a : InBox ν r F) (hν : IsFreeBoundaryState betaChi ν)
    (hu : u ∈ box s) (b : ℕ) : InBox ν (r+b*s) (jump u b F) := by
  induction b with
  | zero => simpa only [jump,zero_mul,add_zero] using a
  | succ b ih =>
    rw [Nat.succ_mul,← add_assoc]
    exact (ih.move hν hu).sub (ih.enlarge (by omega))

theorem Family.inBox (h : Family ν r X) (i : ι) : InBox ν r (X i) :=
  inBox_bounded ν (.of_continuous (h.continuous i)) (h.localize i)

theorem Family.jump_bound (h : Family ν r X) (u : Site) (b : ℕ)
    (σ : SpinConfiguration 2) : (∑ i, |jump u b (X i) σ|) ≤ 2^(b+1) := by
  induction b generalizing σ with
  | zero => simpa only [jump,zero_add,pow_one] using h.bound σ
  | succ b ih =>
    have hh := sum_le_sum (s := univ) (fun i _ =>
      abs_sub (jump u b (X i) (shift u σ)) (jump u b (X i) σ))
    rw [sum_add_distrib] at hh
    rw [pow_succ',two_mul]
    exact hh.trans (add_le_add (ih _) (ih _))

theorem Family.start (h : Family ν r X) (u : Site) (b : ℕ) (hn : 1 ≤ n) :
    (∑ i, prediction (jump u b (X i)) n) ≤ 2^(b+1) := by
  have hx (i : ι) : IsBoundedObservable (jump u b (X i)) :=
    .of_continuous (continuous_jump (h.continuous i) b u)
  have hi (i : ι) (_ : i ∈ univ) := (hx i).integrable (freeCube n)
  refine le_trans (sum_le_sum (fun i h => prediction_le_integral hn (hx i).1 (hi i h))) ?_
  have ha (i : ι) (h : i ∈ univ) := (hi i h).abs
  rw [← integral_finsetSum _ ha]
  simpa only [integral_const,probReal_univ,one_smul] using
    (integral_mono (integrable_finsetSum _ ha) (integrable_const _)
      (h.jump_bound u b))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Spacing
end
