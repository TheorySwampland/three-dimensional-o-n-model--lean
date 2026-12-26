module

public import ONModel3D.StatisticalMechanics.Cylinder.Band.Reverse
import Mathlib.Tactic

/-! One diagonal direction retains at least half of the total difference
order. The choice is common to all insertions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Band

open MeasureTheory Finset
open Cyclic (coeff delta)

variable {N L : ℕ+} {I : Type} [Fintype I]

theorem choose_direction (k : ℕ) (j : I → Fin (k+1)) :
    ∃ rev : Bool, Fintype.card I * k ≤ 2 * ∑ p, keep rev k (j p) := by
  have he : (∑ p, keep false k (j p)) + ∑ p, keep true k (j p) = Fintype.card I * k := by
    rw [← sum_add_distrib]
    simp [keep_add]
  by_cases h : Fintype.card I * k ≤ 2 * ∑ p, keep false k (j p)
  · exact ⟨false,h⟩
  exact ⟨true,by omega⟩

theorem partial_expand (μ : Measure (Cube L → Spin N)) [IsFiniteMeasure μ]
    (i : Fin N) (k : ℕ) (x : I → Cube L) :
    ∃ j : I → Fin (k+1),
      |∫ σ, ∏ p, temporal i k (x p) σ ∂μ| ≤
        2^(Fintype.card I * k) * |∫ σ, ∏ p, part i k (j p) (x p) σ ∂μ| := by
  have h := select μ (fun _ : I => fun j : Fin (k+1) => (k.choose j.val : ℝ))
    (fun p j => part i k j (x p)) (fun p j => continuous_part i k j (x p))
  simpa only [temporal_sum,Nat.abs_cast,sum_choose,prod_const,card_univ,
    ← pow_mul,Nat.mul_comm k] using h

theorem discard_expand (μ : Measure (Cube L → Spin N)) [IsFiniteMeasure μ]
    (i : Fin N) (k : ℕ) (x : I → Cube L) (j : I → Fin (k+1)) (rev : Bool) :
    ∃ u : ∀ p, Fin (discard rev k (j p)+1),
      |∫ σ, ∏ p, part i k (j p) (x p) σ ∂μ| ≤
        2^(Fintype.card I * k) *
          |∫ σ, ∏ p, delta rev (place rev (x p) k (j p) (u p).val)
            (keep rev k (j p)) i σ ∂μ| := by
  obtain ⟨u,hu⟩ := select μ (fun p => coeff (discard rev k (j p)))
    (fun p v => delta rev (place rev (x p) k (j p) v.val) (keep rev k (j p)) i)
    (fun _ _ => Cyclic.continuous_delta _ _ _ _)
  simp only [sum_abs_coeff] at hu
  refine ⟨u,?_⟩
  simp_rw [fun p σ => part_sum i k (j p) (x p) σ rev]
  refine hu.trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
  calc
    _ ≤ ∏ _ : I, (2:ℝ)^k := prod_le_prod₀ (fun _ _ => by positivity)
        (fun p _ => pow_le_pow_right₀ (by norm_num) (keep_le (!rev) k (j p)))
    _ = _ := by rw [prod_const,card_univ,← pow_mul,Nat.mul_comm k]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Band
end
