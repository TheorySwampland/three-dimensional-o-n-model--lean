module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Sparse.Reweight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Thread.Accurate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Thread.Coefficient
import Mathlib.Tactic.Linarith

/-! The stationary specialization of the full path comparison. Exceptional
paths use only a second moment of the original truncated density. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Sparse

open Real Filter Finset

open WordJet WordJet.Thread PowerSeries
open scoped Classical

variable {H : History} {z : Thread.Path H} {k m : ℕ} {a τ K : ℝ}

/-- The stationary comparison evaluates the zeroth coefficient in the
new displacement after reading the moving polynomial. -/
def evaluation (z : Thread.Path H) (m : ℕ) (x : H.law.Ω) :=
  coeff 0 (read m (z.first x H.length))

theorem evaluation_second
    (hmom : ∀ j ≤ m, ∑ x ∈ H.law.atoms, H.law.q x *
      (testNorm k a (coeff j (z.first x H.length))) ^ 2 ≤ K) :
    ∑ x ∈ H.law.atoms, H.law.q x * evaluation z m x ^ 2 ≤ (m+1:ℝ)^3 * K := by
  let X (x : H.law.Ω) (i : ℕ) := testNorm k a (coeff i (z.first x H.length))
  have hb := sum_moment (u := range (m+1)) H.law.right nonempty_range_add_one X
    (fun _ _ _ _ => apply_nonneg _ _) (d := 2) (fun i hi => hmom i (mem_range_succ_iff.mp hi))
  rw [card_range, Nat.cast_add, Nat.cast_one] at hb
  apply le_trans _ hb
  refine sum_le_sum fun x hx => mul_le_mul_of_nonneg_left ?_ (H.law.right x hx)
  apply sq_le_sq.mpr
  rw [abs_of_nonneg (sum_nonneg (s := range (m+1)) (f := X x) fun _ _ => apply_nonneg _ _)]
  rw [evaluation, WordJet.read, map_sum]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun _ _ => test_constant k a _)

/-- A relative expansion on the long path, against a stationary
constant term, yields absolute variation with no density-ratio moments. -/
theorem path_variation {R : ℕ} (ha : 0 < a) (ha' : a ≤ 1/4)
    (h : z.Relative k m a τ (a ^ (2*(R+2))) (a ^ (2*(R+2))))
    (hs : ∀ x ∈ H.law.atoms, coeff 0 (z.second x H.length) = 1)
    (h₀ : ∑ x ∈ H.law.atoms, H.law.q x ≤ 1)
    (h₂ : ∑ x ∈ H.law.atoms, H.law.q x * evaluation z m x ^ 2 ≤ (a⁻¹)^2) :
    variation H.law.atoms H.law.p (fun x => H.law.q x * evaluation z m x) ≤ a ^ R := by
  obtain ⟨g, hg, hmass, he⟩ := h
  refine variation_power H.law _ ha ha' R (hg.trans (H.subset τ)) h₀ hmass ?_ h₂
  intro x hx
  obtain ⟨_, hq, hu⟩ := he x hx
  refine ⟨hq, ?_⟩
  have htest := (test_constant k a _).trans hu
  rw [map_sub, coeff_C_mul, hs x (H.subset τ (hg hx)), mul_one] at htest
  exact htest.trans (pow_le_pow_of_le_one ha.le (by linarith only [ha']) (by omega))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Sparse
