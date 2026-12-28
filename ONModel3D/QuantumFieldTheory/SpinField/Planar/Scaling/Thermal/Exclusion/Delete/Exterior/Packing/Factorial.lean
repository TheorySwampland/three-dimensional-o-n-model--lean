module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Packing.Step
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Packing.Table
public import Mathlib.Data.Nat.Factorial.Basic

/-! The product of the final inverse cubes on all legally ordered
configurations has a factorial integral bound. The cost constant does
not depend on the number of insertions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Packing

open MeasureTheory Module
open scoped Classical ENNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
variable {ν : Measure E} [IsFiniteMeasure ν] {S : Finset E} {B c : ℝ} {M : ℕ}

theorem Budget.factorial (h : Budget ν S B) (hd : finrank ℝ E = 3) (hm : ν ≤ μ)
    (hc : 0 < c) (hu : c ≤ 1) (hB : cost μ c ≤ B) (hb : 0 < B)
    (hs : ∀ S : Finset E, ∀ y ∉ S, (shrinking S y).card ≤ M) (n : ℕ) :
    total ν c S n ≤ ENNReal.ofReal
      (price S * (rate c B M ^ n * ((S.card+1).ascFactorial n : ℝ))) := by
  induction n generalizing S with
  | zero => simp [total_zero]
  | succ n ih =>
    let A := rate c B M ^ n * (((S.card+1)+1).ascFactorial n : ℝ)
    have hA : 0 ≤ A := mul_nonneg (pow_nonneg (rate_pos hc hb _).le _) (Nat.cast_nonneg _)
    refine (total_succ ν c S n).trans (le_trans ?_ ((h.step hc hu hA (hs S)).trans_eq ?_))
    · refine lintegral_mono fun y => ?_
      split
      · rename_i hy
        have he := ih (h.insert hd hm hc hu hB hy)
        rw [Finset.card_insert_of_notMem (hy.new hc)] at he
        exact he
      exact le_rfl
    apply congrArg ENNReal.ofReal
    unfold A
    rw [Nat.ascFactorial_succ,← Nat.succ_ascFactorial,Nat.cast_mul,Nat.cast_add,
      Nat.cast_one,pow_succ]
    ring

theorem factorial (hd : finrank ℝ E = 3) (hm : ν ≤ μ) (hc : 0 < c) (hu : c ≤ 1) :
    ∃ C > (0:ℝ), ∀ n : ℕ,
      (∫⁻ x, table c ∅ x ∂law ν n) ≤ ENNReal.ofReal (C^n * (n.factorial:ℝ)) := by
  obtain ⟨M,hM⟩ := finite_overlap E
  let B := max 1 (max (ν.real Set.univ) (cost μ c))
  have hb : 0 < B := zero_lt_one.trans_le (le_max_left ..)
  have h₀ : ν.real Set.univ ≤ B := (le_max_left _ _).trans (le_max_right ..)
  have h₁ : cost μ c ≤ B := (le_max_right _ _).trans (le_max_right ..)
  refine ⟨rate c B M,rate_pos hc hb _,fun n => ?_⟩
  simpa only [total,price,Finset.prod_empty,Finset.card_empty,zero_add,Nat.one_ascFactorial,one_mul]
    using (Budget.empty h₀).factorial hd hm hc hu h₁ hb hM n

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Packing
