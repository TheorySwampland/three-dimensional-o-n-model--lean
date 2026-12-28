module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.White.Weak.Square
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Hilbert-Schmidt control of two independent Wick rows
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Report.White

open Critical NonGaussian NonGaussian.Pairing MeasureTheory Filter
open scoped Topology

namespace Weak


variable {ι V : Type} [Fintype ι] [LinearOrder ι] [Fintype V]

private theorem factorial_step (n : ℕ) {D F : ℝ} (hD : 0 ≤ D) (hF : 0 ≤ F) :
    ((n-1 : ℕ) : ℝ) * (((n-1 : ℕ) : ℝ) *
      (D^2 * (((n-2).factorial : ℝ) * D^(n-2) * F))) ≤ (n.factorial : ℝ) * D^n * F := by
  cases n with
  | zero => simpa
  | succ n =>
    cases n with
    | zero => simpa using mul_nonneg hD hF
    | succ n =>
      simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero]
      calc
        _ ≤ ((n+2 : ℕ) : ℝ) * (((n+1 : ℕ) : ℝ) *
            (D^2 * ((n.factorial : ℝ) * D^n * F))) := by gcongr; omega
        _ = _ := by
          rw [Nat.factorial_succ, Nat.factorial_succ]
          push_cast
          ring

omit [Fintype ι] [LinearOrder ι] in
private theorem cauchy (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i)^2 ≤ s.card * ∑ i ∈ s, f i^2 := by
  simpa using Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ)) f

theorem total (K : V → V → ℝ) {D : ℝ} (hD : 0 ≤ D)
    (hK : (∑ i, ∑ j, K i j ^ 2) ≤ D^2) (s : Finset ι) :
    (Fintype.card V : ℝ)^s.card * (∑ w, placed K s w ^ 2) ≤
      (s.card.factorial : ℝ) * D^s.card * Fintype.card (ι → V) := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simp [placed]
    let i := s.min' hs
    have hi : i ∈ s := s.min'_mem hs
    let t := s.erase i
    let A (j : ι) (w : ι → V) := K (w i) (w j) * placed K (t.erase j) w
    let N := (Fintype.card V : ℝ)
    let F := (Fintype.card (ι → V) : ℝ)
    have hN : 0 ≤ N := Nat.cast_nonneg _
    have hF : 0 ≤ F := Nat.cast_nonneg _
    have ht : t.card = s.card - 1 := Finset.card_erase_of_mem hi
    have hc (w : ι → V) : placed K s w ^ 2 ≤ t.card * ∑ j ∈ t, A j w ^ 2 := by
      rw [placed, pairSum_step _ hi s.min'_le]
      exact cauchy t (fun j => A j w)
    have he (j : ι) (hj : j ∈ t) :
        N^s.card * (∑ w, A j w ^ 2) ≤
          D^2 * (((s.card-2).factorial : ℝ) * D^(s.card-2) * F) := by
      have hj' : j ≠ i := (Finset.mem_erase.mp hj).1
      have hz : i ∉ t.erase j :=
        fun h => Finset.notMem_erase _ _ (Finset.mem_of_mem_erase h)
      have hn : (t.erase j).card + 2 = s.card := by
        have h₁ := Finset.card_erase_add_one hi
        have h₂ := Finset.card_erase_add_one hj
        unfold t at *
        omega
      calc
        _ = N^(t.erase j).card * (N^2 * ∑ w, A j w ^ 2) := by
          rw [← mul_assoc, ← pow_add, hn]
        _ = (∑ x, ∑ y, K x y ^ 2) *
            (N^(t.erase j).card * ∑ w, placed K (t.erase j) w ^ 2) := by
          rw [show N^2 * (∑ w, A j w ^ 2) = _ from
            pair_step K i j hj' _ hz (Finset.notMem_erase j t), mul_left_comm]
        _ ≤ D^2 * (((t.erase j).card.factorial : ℝ) * D^(t.erase j).card * F) :=
          mul_le_mul hK (ih _ (erase_pair_ssubset hi j)) (by positivity) (sq_nonneg _)
        _ = _ := by rw [show (t.erase j).card = s.card - 2 by omega]
    calc
      _ ≤ N^s.card * (∑ w, t.card * ∑ j ∈ t, A j w ^ 2) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun w _ => hc w) (pow_nonneg hN _)
      _ = t.card * (∑ j ∈ t, N^s.card * ∑ w, A j w ^ 2) := by
        rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm, mul_left_comm]
      _ ≤ t.card * (∑ _ ∈ t, D^2 * (((s.card-2).factorial : ℝ) * D^(s.card-2) * F)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum he) (Nat.cast_nonneg _)
      _ ≤ _ := by
        rw [Finset.sum_const, nsmul_eq_mul, ht]
        exact factorial_step _ hD hF

theorem square_bound [Nonempty V] (K : V → V → ℝ) {D : ℝ} (hD : 0 ≤ D)
    (hK : (∑ i, ∑ j, K i j ^ 2) ≤ D^2) (n : ℕ) :
    (∑ w : Fin n → V, placed K Finset.univ w ^ 2) ≤ (n.factorial : ℝ) * D^n := by
  have hp : 0 < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have h := total K hD hK (Finset.univ : Finset (Fin n))
  rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, mul_comm] at h
  exact (mul_le_mul_iff_left₀ (pow_pos hp n)).mp h

end Weak

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Report.White
end
