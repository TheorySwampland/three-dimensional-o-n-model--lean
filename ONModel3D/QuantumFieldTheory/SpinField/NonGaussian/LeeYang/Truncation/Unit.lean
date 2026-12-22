module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Truncation.Even

/-! At unit variance the vanishing fourth shortage forces every fixed labelled chain mass to equal one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Truncation

open Polynomial Filter Set
open scoped Topology
open Complex (I)
open StatisticalMechanics.LeeYang
open Pole (Resolves blade)
variable {p q u : ℝ[X]} {d n k : ℕ} {s t r R A B : ℝ} {z : ℂ}

theorem pack_unit {a : ℕ → ℝ} (h : pack a ∈ splitClosure)
    (h0 : a 0 = 1) (h1 : a 1 = 1) (h2 : a 2 = 1) : a = 1 := by
  have ho := powerSum_even (pack_odd a)
  have ht : powerSum (pack a) 1 = 2 := by
    rw [powerSum_eq,Finset.sum_range_one,ho 0]
    norm_num [pack,h1,Nat.factorial]
  have hz (j : ℕ) (hj : j ≠ 1) : powerSum (pack a) j = 0 := by
    rcases Nat.even_or_odd j with ⟨k,hk⟩|⟨k,hk⟩
    · rw [show j = 2*k by omega,ho]
    have he : j = 2*(k-1)+3 := by omega
    refine le_antisymm ?_ (by rw [show j = 2*k+1 by omega];exact powerSum_nonneg h k)
    rw [he]
    exact (powerSum_le h (ho 2) (k-1)).trans (by simp [powers,h1,h2])
  funext k
  change a k = 1
  induction k with
  | zero => exact h0
  | succ k ih =>
    by_cases he : k = 0
    · exact he.symm ▸ h1
    have hp := hz (2*k+1) (by omega)
    rw [powerSum_eq,Finset.sum_eq_single_of_mem 1 (Finset.mem_range.mpr (by omega)),ht,
      show 2*k+1-1 = 2*k by omega,show 2*k+1+1 = 2*(k+1) by omega,
      pack_even,pack_even,ih,pow_succ,Nat.factorial_succ] at hp
    · push_cast at hp
      rw [show (2:ℝ) * k+1+1 = ((k:ℝ)+1)*2 by ring] at hp
      field_simp at hp
      rw [mul_zero] at hp
      exact sub_eq_zero.mp ((mul_eq_zero.mp hp).resolve_left
        (mul_ne_zero (pow_ne_zero _ (by norm_num)) two_ne_zero))
    exact fun j _ hj => by rw [hz j hj,zero_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Truncation
end
