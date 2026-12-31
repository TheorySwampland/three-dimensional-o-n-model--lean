module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Symmetry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Ring.Extensive
import Mathlib.Tactic.Abel

/-! The potential on each finite panel determines one layer by a
successive difference. The sum telescopes exactly on every panel,
and the centered sum differs at most by a scalar and a small tail. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Field

open Finset Reference
open Meet.Reading (Hilbert)
open Recovery.Letter.Restart.Symmetry (Group3)
open Chain.Scale.Report.Gain.Carrier (Decays)
open Chain.Scale.Report.Gain.Carrier.Balance (NormLE layers_tail)
open Chain.Scale.Report.Gain.Carrier.Feedback (summed)
open Chain.Scale.Report.Gain.Carrier.Spin (carryWord)
open Chain.Scale.Report.Gain.Carrier.Tier (zeroMean zeroMean_sum)
open Reverse (lift)
open Real (exp)
open scoped Classical

variable {A : Type} {β : Group3 →* Equiv.Perm A} {H : Layers A}

def blockDifference (H : Layers A) : Layers A
  | 0 => H 0
  | j+1 => H (j+1) - lift (Nat.le_succ j) (H j)

def increment : Module.End ℝ (Layers A) where
  toFun := blockDifference
  map_add' F G := by
    funext r
    cases r with
    | zero => rfl
    | succ j =>
      simp only [blockDifference,Pi.add_apply,map_add]
      abel
  map_smul' c F := by
    funext r
    cases r with
    | zero => rfl
    | succ j =>
      simp only [blockDifference,Pi.smul_apply,RingHom.id_apply,map_smul,smul_sub]

theorem increment_zero (H : Layers A) : increment H 0 = H 0 := rfl

theorem increment_succ (H : Layers A) (j : ℕ) :
    increment H (j+1) = H (j+1) - lift (Nat.le_succ j) (H j) := rfl

theorem increment_carry (h : Invariant β H) : Invariant β (increment H) := by
  intro r a x
  cases r with
  | zero => exact h 0 a x
  | succ j =>
    rw [increment_succ,Pi.sub_apply,Pi.sub_apply,h]
    exact congrArg (_ - ·) (h j a (Meet.Reading.project (Critical.Cut.box_subset (Nat.le_succ j)) x))

variable [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {k : ℕ} {δ D : ℝ} {q : Letters A}

theorem increment_sum (q : Letters A) (H : Layers A) (N : ℕ) :
    ∑ j ∈ range (N+1), (Hilbert.tests q).expand (box j) (increment H j) =
      (Hilbert.tests q).expand (box N) (H N) := by
  induction N with
  | zero => rw [sum_range_one,increment_zero]
  | succ N ih =>
    rw [sum_range_succ,ih,increment_succ,← (Hilbert.tests q).expand_sub]
    have he : (Hilbert.tests q).expand (box (N+1)) (lift (Nat.le_succ N) (H N)) =
        (Hilbert.tests q).expand (box N) (H N) :=
      ((Hilbert.tests q).expand_refine (Critical.Cut.box_subset (Nat.le_succ N)) (H N)).symm
    rw [he,add_sub_cancel]

theorem increment_tail (hk : 1 ≤ k) (hδ : 0 < δ)
    (hf : Decays q (2*k) δ D (increment H)) :
    ∃ c : ℝ, ∀ N, NormLE q (2*k) (D*exp (-(δ*((N+1:ℕ):ℝ))))
      (summed q (zeroMean q (increment H)) + c • (Hilbert.tests q).one -
        (Hilbert.tests q).expand (box N) (H N)) := by
  obtain ⟨c,hc⟩ := zeroMean_sum hδ hk hf
  refine ⟨c,fun N => ?_⟩
  rw [← hc,add_sub_cancel,← increment_sum]
  exact layers_tail (by omega) hδ hf _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Field
end
