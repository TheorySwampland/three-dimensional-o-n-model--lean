module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.CostDecay
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Dyadic block signals in longitudinal-zero/sparse.md, lines 74–85.
Block averaging preserves the probability interval. In normalized block
coordinates the signal is the centered block sum at long-wave scale times
the inverse square root of the block volume in the unit cube. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.Sparse

variable {n j : ℕ}

theorem cellProjection_mem (j : ℕ) {R a η : ℝ} {x : EuclideanSpace ℝ (Cell n)}
    (hR : 0 < R) (hx : ∀ i, a + R * x i ∈ Set.Icc η (1 - η)) (i : Cell n) :
    a + R * cellProjection n j x i ∈ Set.Icc η (1 - η) := by
  have ht (z : ℝ) : a + R * z ∈ Set.Icc η (1 - η) ↔
      z ∈ Set.Icc ((η - a) / R) ((1 - η - a) / R) := by
    rw [Set.mem_Icc, Set.mem_Icc, div_le_iff₀ hR, le_div_iff₀ hR, sub_le_iff_le_add,
      add_comm a, mul_comm R]
    simp only [le_sub_iff_add_le]
  exact (ht _).mpr (blockProjection_mem_Icc (bucket n j) (fun k => (ht _).mp (hx k)) i)

def cellCoordinates (n j : ℕ) := blockCoordinates (bucket n j)

theorem norm_cellProjection (n j : ℕ) (x : EuclideanSpace ℝ (Cell n)) :
    ‖cellProjection n j x‖ = ‖cellCoordinates n j x‖ :=
  norm_blockProjection (bucket n j) x

theorem dist_cellProjection (n j : ℕ) (x y : EuclideanSpace ℝ (Cell n)) :
    dist (cellProjection n j x) (cellProjection n j y) =
      dist (cellCoordinates n j x) (cellCoordinates n j y) :=
  dist_blockProjection (bucket n j) x y

private theorem cell_normalization (h : j ≤ n) (s : ℝ) :
    s / (2 : ℝ)^n / Real.sqrt (((2 : ℝ)^(n-j))^3) =
      (Real.sqrt ((2 : ℝ)^j))^3 * (((2 : ℝ)^n)^(-(5 : ℝ)/2) * s) := by
  have hs : Real.sqrt (((2 : ℝ)^(n-j))^3) = (Real.sqrt ((2 : ℝ)^(n-j)))^3 := by
    rw [← sq_eq_sq₀ (by positivity) (by positivity), Real.sq_sqrt (by positivity),
      pow_right_comm _ 3 2, Real.sq_sqrt (by positivity)]
  have h5 : (Real.sqrt ((2 : ℝ)^n))^5 = (2 : ℝ)^n * (Real.sqrt ((2 : ℝ)^n))^3 := by
    rw [show (5 : ℕ) = 2 + 3 from rfl, pow_add, Real.sq_sqrt (by positivity)]
  have hm : Real.sqrt ((2 : ℝ)^n) =
      Real.sqrt ((2 : ℝ)^j) * Real.sqrt ((2 : ℝ)^(n-j)) := by
    rw [← Real.sqrt_mul (by positivity), ← pow_add, Nat.add_sub_of_le h]
  rw [hs, Real.rpow_div_two_eq_sqrt _ (by positivity), Real.rpow_neg (by positivity),
    show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, h5, hm, mul_pow]
  field_simp

theorem cellCoordinates_apply (h : j ≤ n) (F : Site → ℝ) (a : ℝ) (b : Cell j) :
    cellCoordinates n j (WithLp.toLp 2 (fun i => (F (site n i) - a) / (2 : ℝ)^n)) b =
      (Real.sqrt ((2 : ℝ)^j))^3 * (((2 : ℝ)^n)^(-(5 : ℝ)/2) *
        ∑ k : Cell (n-j), (F ((2^(n-j) : ℕ) • site j b + site (n-j) k) - a)) := by
  rw [cellCoordinates, blockCoordinates_equiv_apply (cellEquiv h) (cellEquiv_fst h)]
  simp only [site_cellEquiv_symm, card_cell, Nat.cast_pow, Nat.cast_ofNat,
    ← Finset.sum_div]
  exact cell_normalization h _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.Sparse
end
