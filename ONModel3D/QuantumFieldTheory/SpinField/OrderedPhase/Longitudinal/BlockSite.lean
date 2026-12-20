module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.DyadicCell
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Sampling
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp

/-! Sampling a dyadic block in longitudinal-zero/proof.md, line 33.
The local grid is half-open. Every lattice site in the open interior
therefore occurs among its samples. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.Sparse

open Filter

def dyadicScale (n : ℕ) : Scale := ⟨(2 : ℝ) ^ n, pow_pos zero_lt_two n⟩

theorem tendsto_dyadicScale : Tendsto dyadicScale atTop atTop := by
  refine tendsto_atTop.2 fun R => ?_
  exact (tendsto_pow_atTop_atTop_of_one_lt (one_lt_two : (1 : ℝ) < 2)).eventually
    (eventually_ge_atTop R.val)

def blockSite (n j : ℕ) (b : Cell j) (i : Cell (n - j)) : Site :=
  (2 ^ (n - j) : ℕ) • site j b + site (n - j) i

theorem blockSite_injective (n j : ℕ) (b : Cell j) : Function.Injective (blockSite n j b) :=
  fun _ _ he => site_injective (n - j) (add_left_cancel he)

variable {j n : ℕ}

theorem samplePoint_block_offset (h : j ≤ n) (b : Cell j) (x : Site) (d : Fin 3) :
    (2 : ℝ) ^ j * samplePoint (dyadicScale n) x d - (site j b d : ℝ) =
      ((x - (2 ^ (n - j) : ℕ) • site j b) d : ℝ) / (2 : ℝ) ^ (n - j) := by
  have he : (2 : ℝ) ^ n = 2 ^ j * 2 ^ (n - j) := by
    rw [← pow_add, Nat.add_sub_of_le h]
  simp only [samplePoint, dyadicScale, he, Pi.sub_apply, Pi.smul_apply]
  rw [nsmul_eq_mul]
  push_cast
  field_simp

theorem samplePoint_blockSite (h : j ≤ n) (b : Cell j) (i : Cell (n - j)) (d : Fin 3) :
    (2 : ℝ) ^ j * samplePoint (dyadicScale n) (blockSite n j b i) d - (site j b d : ℝ) =
      ((i d).val : ℝ) / (2 : ℝ) ^ (n - j) := by
  rw [samplePoint_block_offset h, blockSite, add_sub_cancel_left]
  simp only [site, Int.cast_natCast]

theorem exists_blockSite (h : j ≤ n) (b : Cell j) {x : Site}
    (hx : ∀ d, (2 : ℝ) ^ j * samplePoint (dyadicScale n) x d - (site j b d : ℝ) ∈
      Set.Ioo (0 : ℝ) 1) : ∃ i, blockSite n j b i = x := by
  let y := x - (2 ^ (n - j) : ℕ) • site j b
  have hy (d : Fin 3) : 0 ≤ y d ∧ y d < ((2 ^ (n - j) : ℕ) : ℤ) := by
    have hd := hx d
    have hp : 0 < (2 : ℝ) ^ (n - j) := by positivity
    rw [samplePoint_block_offset h, Set.mem_Ioo, lt_div_iff₀ hp, zero_mul,
      div_lt_iff₀ hp, one_mul] at hd
    change 0 < (y d : ℝ) ∧ (y d : ℝ) < 2 ^ (n - j) at hd
    exact_mod_cast And.intro hd.1.le hd.2
  let i : Cell (n - j) := fun d => ⟨(y d).toNat, by
    have := hy d
    omega⟩
  have he : site (n - j) i = y := by
    funext d
    exact Int.toNat_of_nonneg (hy d).1
  refine ⟨i, ?_⟩
  rw [blockSite, he, add_comm]
  exact sub_add_cancel _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.Sparse
end
