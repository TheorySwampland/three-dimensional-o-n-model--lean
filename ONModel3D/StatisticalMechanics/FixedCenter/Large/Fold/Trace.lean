module

public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Lattice
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.Linarith

/-! Cyclic folding of a trace of matrices, continuity/fold-spectrum.md,
section 1. Every fold is the Schwarz inequality for the trace. A maximal word
is folded until it alternates between one letter and its adjoint. -/

@[expose] public section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Fold

open Matrix

variable {P : Type*} [Fintype P]

theorem trace_mul_conjTranspose (X : Matrix P P ℂ) :
    trace (X * Xᴴ) = ((∑ z : P × P, ‖X z.1 z.2‖^2 : ℝ) : ℂ) := by
  push_cast
  simp only [trace, diag, Matrix.mul_apply, conjTranspose_apply, Fintype.sum_prod_type,
    ← Complex.mul_conj', Complex.star_def]

theorem norm_trace_mul_conjTranspose (X : Matrix P P ℂ) :
    ‖trace (X * Xᴴ)‖ = (trace (X * Xᴴ)).re := by
  rw [trace_mul_conjTranspose, Complex.ofReal_re, Complex.norm_real, Real.norm_of_nonneg]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- The Schwarz inequality for the trace of a product. -/
theorem norm_trace_mul_sq_le (X Y : Matrix P P ℂ) :
    ‖trace (X * Y)‖^2 ≤ ‖trace (X * Xᴴ)‖ * ‖trace (Yᴴ * Y)‖ := by
  have h1 : trace (X * Y) = ∑ z : P × P, X z.1 z.2 * Y z.2 z.1 := by
    simp only [trace, diag, Matrix.mul_apply, Fintype.sum_prod_type]
  have h3 : trace (Yᴴ * Y) = ((∑ z : P × P, ‖Y z.2 z.1‖^2 : ℝ) : ℂ) := by
    rw [trace_mul_comm, trace_mul_conjTranspose,
      ← (Equiv.prodComm P P).sum_comp (fun z => ‖Y z.1 z.2‖^2)]
    rfl
  rw [norm_trace_mul_conjTranspose, trace_mul_conjTranspose, Complex.ofReal_re, h1, h3,
    Complex.norm_real, Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  calc
    ‖∑ z : P × P, X z.1 z.2 * Y z.2 z.1‖^2 ≤
        (∑ z : P × P, ‖X z.1 z.2‖ * ‖Y z.2 z.1‖)^2 := by
      refine pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le _ _).trans_eq ?_) 2
      exact Finset.sum_congr rfl fun _ _ => norm_mul _ _
    _ ≤ _ := Finset.sum_mul_sq_le_sq_mul_sq _ _ _

/-- A word of length `n` in a finite set of matrices. -/
def IsWord (B : Finset (Matrix P P ℂ)) (n : ℕ) (l : List (Matrix P P ℂ)) : Prop :=
  l.length = n ∧ ∀ b ∈ l, b ∈ B

variable {B : Finset (Matrix P P ℂ)} {n m : ℕ} {l s : List (Matrix P P ℂ)}

omit [Fintype P] in
theorem IsWord.append (hl : IsWord B n l) (hs : IsWord B m s) : IsWord B (n + m) (l ++ s) :=
  ⟨by rw [List.length_append, hl.1, hs.1], fun b hb =>
    (List.mem_append.mp hb).elim (hl.2 b) (hs.2 b)⟩

omit [Fintype P] in
theorem IsWord.star (hB : ∀ b ∈ B, bᴴ ∈ B) (hl : IsWord B n l) :
    IsWord B n (l.map conjTranspose).reverse := by
  refine ⟨by simpa using hl.1, fun b hb => ?_⟩
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hb)
  exact hB c (hl.2 c hc)

variable [DecidableEq P]

theorem exists_max_word (hB : B.Nonempty) (n : ℕ) :
    ∃ l, IsWord B n l ∧ ∀ s, IsWord B n s → ‖trace s.prod‖ ≤ ‖trace l.prod‖ := by
  obtain ⟨b, hb⟩ := hB
  have : Nonempty (Fin n → B) := ⟨fun _ => ⟨b, hb⟩⟩
  obtain ⟨f, hf⟩ := Finite.exists_max
    (fun f : Fin n → B => ‖trace (List.ofFn fun i => (f i : Matrix P P ℂ)).prod‖)
  refine ⟨List.ofFn fun i => (f i : Matrix P P ℂ), ⟨List.length_ofFn, fun c hc => ?_⟩, ?_⟩
  · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hc
    exact (f i).2
  · intro s hs
    obtain ⟨rfl, hm⟩ := hs
    have h := hf fun i => ⟨s.get i, hm _ (List.get_mem s i)⟩
    simpa only [List.ofFn_get] using h

/-- One fold keeps a maximal trace when both halves are words. -/
theorem fold_le {q : ℝ} (hq : ∀ s, IsWord B (2 * m) s → ‖trace s.prod‖ ≤ q)
    (hB : ∀ b ∈ B, bᴴ ∈ B) {X Y : Matrix P P ℂ} (hY : ∃ s, IsWord B m s ∧ s.prod = Y)
    (hX : q ≤ ‖trace (X * Y)‖) : q ≤ ‖trace (X * Xᴴ)‖ := by
  obtain ⟨s, hs, rfl⟩ := hY
  have hy : ‖trace (s.prodᴴ * s.prod)‖ ≤ q := by
    rw [conjTranspose_list_prod, ← List.prod_append]
    exact hq _ (two_mul m ▸ (hs.star hB).append hs)
  have h := norm_trace_mul_sq_le X s.prod
  by_contra! hn
  have hq0 : 0 < q := (norm_nonneg _).trans_lt hn
  have h1 : q^2 ≤ ‖trace (X * s.prod)‖^2 := pow_le_pow_left₀ hq0.le hX 2
  have h2 : ‖trace (X * Xᴴ)‖ * ‖trace (s.prodᴴ * s.prod)‖ ≤ ‖trace (X * Xᴴ)‖ * q :=
    mul_le_mul_of_nonneg_left hy (norm_nonneg _)
  nlinarith only [h, h1, h2, mul_lt_mul_of_pos_right hn hq0]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Fold
