module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Spacing.Zero
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Secant.Price
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Twist.Main
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! At the starting wall of a long difference, first shift each
summand back to the origin. The order-zero result then pays its
true amplitude ratio even when the displacement is much larger
than the original window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Spacing

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open NonGaussian (betaChi)
open NonGaussian.Qualification (amplitude amplitude_pos)
open Stress.Fixed
open Stress.Fixed.Shell (mirror mirror_nonneg)
open Plan.Scale (State Growth)
open Finset Stress.Fixed.Construction
open Stress.Fixed.Construction.Displacement (origin_mem add_mem)

variable {ν : State} {r s b n k h l : ℕ} {B C α : ℝ} {u : Site}
    {ι : Type} [Fintype ι] {X : ι → Observable}

private theorem sub (F G : Observable) (hf : Continuous F) (hg : Continuous G) (n : ℕ) :
    prediction (F-G) n ≤ prediction F n + prediction G n := by
  have h := prediction_add_le (IsBoundedObservable.of_continuous hf)
    ((IsBoundedObservable.of_continuous hg).smul (-1)) n
  rw [prediction_smul,abs_neg,abs_one,one_mul,neg_one_smul,← sub_eq_add_neg] at h
  exact h

private theorem moves
    (hn : 2 ≤ n) (hx : Family ν r X)
    (hu : u ∈ box s)
    {D : ℝ} (hd : 0 < D)
    (hc : WallGate.Cost betaChi (box (4*n)) (box n) (cubeWall (4*n)) D)
    (i : ι) (b : ℕ) {v : Site} (hv : v ∈ box l)
    (hs : r ≤ n) (hl : l + b*s ≤ n) :
    prediction (jump u b (X i) ∘ shift v) (8*n) ≤
      2^b * (D * prediction (X i) n) := by
  induction b generalizing v l with
  | zero =>
    rw [jump,pow_zero,one_mul]
    have hw := Critical.Cut.box_subset (by omega : l ≤ n) hv
    exact Stress.Fixed.Gap.Tower.Secant.shift_cost hw hn hd hc
      (.of_continuous (hx.continuous i)) (dependsOn_box_mono hs (hx.localize i))
  | succ b ih =>
    rw [Nat.succ_mul] at hl
    have h₀ := ih hv (by omega)
    have h₁ := ih (add_mem hv hu) (by omega)
    have ha : jump u (b+1) (X i) ∘ shift v =
        (jump u b (X i) ∘ shift (v+u)) - (jump u b (X i) ∘ shift v) := by
      funext σ
      simp only [jump,Pi.sub_apply,Function.comp_apply]
      congr 2
      ext x
      simp [shift,add_assoc]
    have hi := continuous_jump (hx.continuous i) b u
    rw [ha,pow_succ',mul_assoc,two_mul]
    exact (sub _ _ (hi.comp (continuous_shift _)) (hi.comp (continuous_shift _)) _).trans
      (add_le_add h₁ h₀)

def Initial (ν : State) (b : ℕ) (A : ℝ) : Prop :=
  ∀ {r n s : ℕ} {u : Site} {ι : Type} [Fintype ι] {X : ι → Observable},
    1 ≤ r → 2 ≤ n → r+b*s ≤ n → u ∈ box s → Family ν r X →
      predictionSum X u b (8*n) ≤ A * (amplitude ν (8*n) / amplitude ν r)


theorem initial (a : Growth ν α C) (ht : Current.BoundedTwist) {M : ℝ}
    (hM : 0 < M) (h : Base ν M) (b : ℕ) :
    ∃ A : ℝ, 0 < A ∧ Initial ν b A := by
  obtain ⟨D,hD,hc⟩ := WallGate.cost_inner ht
  have hp := a.constant_pos
  refine ⟨2^b * D * M * (C * 8^2),by positivity,?_⟩
  intro r n s u ι _ X hr hn hs hu hx
  have hrn : r ≤ n := by omega
  have hg (i) (_ : i ∈ (univ : Finset ι)) :
      prediction (jump u b (X i)) (8*n) ≤ 2^b * (D * prediction (X i) n) := by
    have he : shift (0:Site) = (id : SpinConfiguration 2 → SpinConfiguration 2) := by
      funext σ x
      simp only [shift,zero_add,id_eq]
    have hy := moves hn hx hu hD (hc n hn) i b (origin_mem 0) hrn (by omega)
    rwa [he,Function.comp_id] at hy
  refine (sum_le_sum hg).trans ?_
  rw [← mul_sum,← mul_sum]
  have hu' := compare_ratio (k := 8) a (by omega : 1 ≤ n) (by omega : n ≤ 8*n) le_rfl r
  have hq := (h hr hrn hx).trans (mul_le_mul_of_nonneg_left hu' hM.le)
  push_cast at hq
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hq hD.le)
    (by positivity : (0:ℝ) ≤ 2^b)).trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Spacing
end
