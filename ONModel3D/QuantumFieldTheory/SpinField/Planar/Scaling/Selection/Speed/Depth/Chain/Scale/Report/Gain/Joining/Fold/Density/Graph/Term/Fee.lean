module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Residue.Kernel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Tile.Compare
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Budget a single simultaneous testNorm estimate on each measured arm. Its precision is chosen before the base time, the anchor and the insertion direction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Term

open Filter Finset Meet WordJet
open PowerSeries (coeff)
open Real (exp)

variable {ι : Type} [Fintype ι] {l : Filter ℕ} {w : ℕ → ℝ}

def contraction (T : ℕ → ι → Direction) (P : ℕ → ℕ → ι → ℝ) (m k : ℕ) : ℝ :=
  ∑ d ∈ range (k+1), ∑ l₀ ∈ range m, ∑ i,
    coeff d (T l₀ i) * P l₀ (k-d) i

theorem contract_error {k r m : ℕ} {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h : r ≤ k) {T T' : ℕ → ι → Direction} {P : ℕ → ℕ → ι → ℝ}
    (hc : ∀ j < m, ∀ i, testNorm k 1 (T j i - T' j i) ≤ A)
    (hp : ∀ j < m, ∀ d ≤ k, ∀ i, |P j d i| ≤ B) :
    |contraction T P m r - contraction T' P m r| ≤
      (k+1:ℕ) * ((m:ℝ) * (Fintype.card ι * (A * B))) := by
  unfold contraction
  simp only [← sum_sub_distrib]
  calc
    _ ≤ ∑ _d ∈ range (r+1), ∑ _j ∈ range m, ∑ _i : ι, A * B := by
      refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun d hd =>
        (abs_sum_le_sum_abs ..).trans (sum_le_sum fun j hj =>
          (abs_sum_le_sum_abs ..).trans (sum_le_sum fun i _ => ?_)))
      rw [← sub_mul,abs_mul,← map_sub]
      have hd' := (Nat.le_of_lt_succ (mem_range.mp hd)).trans h
      exact mul_le_mul ((Residue.observe hd').trans (hc j (mem_range.mp hj) i))
        (hp j (mem_range.mp hj) _ ((Nat.sub_le _ _).trans h) i) (abs_nonneg _) hA
    _ ≤ _ := by
      simp only [sum_const,card_univ,card_range,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.succ_le_succ h)) (by positivity)

theorem buy_contraction (ι : Type) [Fintype ι]
    (hw : PositiveScale l w) (k M : ℕ) {B : ℝ} (hB : 0 ≤ B) :
    ∃ m : ℕ, ∀ᶠ u in l, ∀ r ≤ k, ∀ n : ℕ, (n:ℝ) ≤ 2*B*window w u →
      ∀ T T' : ℕ → ι → Direction, ∀ P : ℕ → ℕ → ι → ℝ,
      (∀ j < n, ∀ i, testNorm k 1 (T j i - T' j i) ≤ w u^m) →
      (∀ j < n, ∀ d ≤ k, ∀ i, |P j d i| ≤ exp ((2*B+1)*window w u)) →
      |contraction T P n r - contraction T' P n r| ≤ w u^M/2 := by
  obtain ⟨m,hm⟩ := Lag.Puncture.Tile.rate hw
    ((k+1:ℕ)*(2*B)*(Fintype.card ι:ℝ)) (2*B+1+1) M
  refine ⟨m,?_⟩
  filter_upwards [hw.pos,hm] with u hu hs r hr n hn T T' P ht hp
  refine (contract_error (pow_nonneg hu.le _) (Real.exp_pos _).le hr ht hp).trans
    (le_trans ?_ hs)
  have he : (n:ℝ) ≤ 2*B*exp (window w u) :=
    hn.trans (mul_le_mul_of_nonneg_left ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)) (mul_nonneg zero_le_two hB))
  rw [add_mul (2*B+1),one_mul,Real.exp_add]
  exact (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right he (by positivity))
    (Nat.cast_nonneg (α := ℝ) (k+1))).trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Term
end
