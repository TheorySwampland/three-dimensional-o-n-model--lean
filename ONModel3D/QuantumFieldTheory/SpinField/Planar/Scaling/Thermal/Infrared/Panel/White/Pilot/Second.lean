module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Pilot.Second.Bound
import Mathlib.Tactic.Positivity

/-! An upper bound on a trial norm uniform in the center and in the
fixed exterior spins. The comparison uses the free state on the
same thermal row, for the same power-law cutoff. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Pilot

open MeasureTheory StatisticalMechanics PhaseDiagram Finset
open Equator.Window.Ramp.Budget
open Equator.Window.Ramp.Budget.Trial.Relay (reading offset reading_square)
open Plan.Scale (leg)

local notation "Ω" => SpinConfiguration 2

theorem second_full (ht : Current.BoundedTwist) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (b : Length.Band) (o : Site) (l : ℕ), 1 ≤ l → (l:ℝ)*m b ≤ 1 →
      (∫ τ, ‖reading (offset o l) (1 / leg (XY.freeState b) l) τ‖ ^ 2
        ∂(XY.freeState b).toMeasure) ≤ C := by
  obtain ⟨_,C,_,_,hC,hrow⟩ := Power.rows_of_current ht
  refine ⟨4096*C,one_le_mul_of_one_le_of_one_le (by norm_num) hC,fun b o l hl hm => ?_⟩
  simpa only [one_pow, mul_one] using
    Probe.trial_square (o := o) (hrow b b.property l hm) hl le_rfl 1

theorem second (ht : Current.BoundedTwist) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (b : Length.Band) (o : Site) (l d : ℕ), 1 ≤ l → 2*l ≤ d →
      (d:ℝ)*m b ≤ 1 → ∀ σ : Ω,
      (∫ τ, ‖reading (offset o l) (1 / leg (XY.freeState b) l) τ‖ ^ 2
        ∂(updateLaw b (move o (box d)) σ).toMeasure) ≤ C := by
  obtain ⟨A,hA,ha⟩ := second_full ht
  obtain ⟨K,hK,hp⟩ := update_pair ht
  refine ⟨max 1 (K*A),le_max_left ..,?_⟩
  intro b o l d hl hd hm σ
  have hm' := (mul_le_mul_of_nonneg_right ((Nat.cast_le (α := ℝ)).mpr (by omega : l ≤ d))
    (Thermal.m_nonneg (Length.in_band b.property))).trans hm
  have hab := ha b o l hl hm'
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left hab hK.le).trans (le_max_right ..))
  rw [reading_square, reading_square, mul_left_comm K]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun x hx => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun y hy => ?_
  have hr := integral_spin_inner_eq (Length.Return.Active.band b).regular.reflection.stationary x y
  exact (hp b o l d hd hm σ x hx y hy).trans_eq
    (congrArg (K * ·) hr.symm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Pilot
