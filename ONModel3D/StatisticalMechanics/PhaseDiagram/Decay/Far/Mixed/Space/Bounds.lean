module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Mixed.Space.Shell

/-! The moment bounds hold simultaneously for all smoothing widths. Only the
fixed distance between the inner scale and the core enters the constant. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Mixed

open Filter Finset MeasureTheory
open Duration (Window window windowed continuous_window)
open Threshold (BoundaryState)
open scoped Topology ComplexConjugate

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)} {β : ℝ}
open Duration (two unit)
open Ratio (relative two_add two_smul_right)
open Ratio.Far (seed seed_nonneg sum_seed)
open Combine (IsShell)
open Constant (leaf leaf_source)
open Graph.State (mass)
open Backward (Paired)

variable {H K u : ℝ} {n m w Q : ℕ} {U W : Window}

theorem control_shell (hH : 1 ≤ H) (hHK : H ≤ K) (hK : H ^ 2 * 2 ^ Q ≤ K)
    (hU : Shell i j ν H (m + Q) U) (hW : Shell i j ν H n W) (hn : m + Q ≤ n)
    (hQ : 1 ≤ Q) (w : ℕ) :
    Control i j ν (box (2 ^ m)) (seed (2 ^ m)) (leaf m w) ((2 ^ m : ℝ)⁻¹ • U)
      (K / 2 ^ m) ((2 ^ m : ℝ)⁻¹ • W) := by
  refine ⟨smul_nonneg (by positivity) hW.nonneg, ?_, ?_⟩
  · rw [Settle.two_source, two_smul_right]
    have h1 := (Shell.pair hH hU hW hn).trans (show H ^ 2 * 2 ^ (m + Q) ≤ K * 2 ^ m by
      rw [add_comm m Q, pow_add, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hK (by positivity))
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (by positivity))
      (by positivity)).trans_eq (by field_simp)
  · calc _ ≤ ∑ x ∈ box (2 ^ m), seed (2 ^ m) x * (K / 2 ^ m) ^ 2 := by
          refine sum_le_sum fun x hx => mul_le_mul_of_nonneg_left ?_ (seed_nonneg _ _)
          obtain ⟨h1, h2⟩ := hW.response (leaf_source (w := w) hx)
            (Nat.pow_le_pow_right two_pos (by omega))
          rw [two_smul_right, inv_mul_eq_div]
          exact pow_le_pow_left₀ (by positivity)
            (div_le_div_of_nonneg_right (h2.trans hHK) (by positivity)) 2
      _ = _ := by rw [← sum_mul, sum_seed subset_rfl, one_mul]

theorem control_leaf (h : BoundaryState β ν) (hij : i ≠ j) (hHK : H ≤ K) (hK : 200000 ≤ K)
    (hU : Shell i j ν H (m + Q) U) (hQ : 1 ≤ Q) (w : ℕ) {x : Site} (hx : x ∈ box (2 ^ m)) :
    Control i j ν (box (2 ^ m)) (seed (2 ^ m)) (leaf m w) ((2 ^ m : ℝ)⁻¹ • U)
      (K / 2 ^ m) (leaf m w x) := by
  refine ⟨Constant.leaf_nonneg _ _ _, ?_, ?_⟩
  · rw [Settle.two_source, inv_mul_eq_div, Triangle.two_comm (Growth.reflected h).2.1 hij]
    exact div_le_div_of_nonneg_right
      ((hU.response (leaf_source hx) (Nat.pow_le_pow_right two_pos (by omega))).2.trans hHK)
      (by positivity)
  · exact (leaf_square h hij w hx).trans (pow_le_pow_left₀ (by positivity)
      (div_le_div_of_nonneg_right hK (by positivity)) 2)

theorem bounds (h : BoundaryState β ν) (hij : i ≠ j) (hH : 1 ≤ H)
    (hU : Shell i j ν H (m + Q) U) (hW : Shell i j ν H n W) (hn : m + Q ≤ n)
    (hQ : 1 ≤ Q) (w : ℕ)
    (ha : ∀ x ∈ box (2 ^ m), mass i j ν (U + W) {unit x, unit x} ≤ 8 * u) :
    Bounds i j ν m w u (200000 + H + 2 * (H ^ 2 * 2 ^ Q)) (2 ^ m) U W := by
  let K := 200000 + H + 2 * (H ^ 2 * 2 ^ Q)
  have h1 : 0 ≤ H ^ 2 * 2 ^ Q := by positivity
  have h2 : H ≤ K := by simp only [K]; linarith
  have h3 : H ^ 2 * 2 ^ Q ≤ K := by simp only [K]; linarith
  refine ⟨hU.nonneg, hW.nonneg, ?_, ha, fun x hx =>
    control_leaf h hij h2 (by simp only [K]; linarith) hU hQ w hx,
    control_shell hH h2 h3 hU hU le_rfl hQ w, control_shell hH h2 h3 hU hW hn hQ w⟩
  rw [two_add]
  calc _ ≤ H ^ 2 * 2 ^ (m + Q) + H ^ 2 * 2 ^ (m + Q) :=
        add_le_add (Shell.pair hH hU hU le_rfl) (Shell.pair hH hU hW hn)
    _ = 2 * (H ^ 2 * 2 ^ Q) * 2 ^ m := by rw [pow_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)

/-- Moment bounds for the hard and smoothed labels on a late pair of scales. -/
theorem bounds_paired (hN : 2 ≤ N.val) (h : BoundaryState β ν) (hij : i ≠ j)
    (hq : Combine.Quadratic ν) (hs : Selected i j ν) (C : ℝ) :
    ∃ Q₀ : ℕ, ∀ Q ≥ Q₀, ∃ K : ℝ, 2 ≤ K ∧ ∀ U, IsCore i j ν (1 / 16) (1 / 8) C Q U →
      Paired i j ν fun m n => ∀ W, IsShell i j ν (1 / 16) (1 / 8) C (2 ^ n) W →
        ∀ w, Bounds i j ν m w (relative i j ν m) K (2 ^ m) (U m) W := by
  obtain ⟨H, hH, a, hsize⟩ := shells hN h hij hq C
  obtain ⟨Q₀, hA⟩ := Backward.Double.above hN h hij hq hs.steady hs.smooth C one_pos
  refine ⟨Q₀ + 1, fun Q hQ => ⟨200000 + H + 2 * (H ^ 2 * 2 ^ Q), ?_, fun U hU => ?_⟩⟩
  · linarith [show 0 ≤ H ^ 2 * 2 ^ Q by positivity]
  obtain ⟨δ, hδ, κ, hκ, M, m₀, hA⟩ := hA Q (by omega) U hU.2
  obtain ⟨m₁, hm₁⟩ := eventually_atTop.mp hU.2
  refine ⟨δ, hδ, κ, hκ, M + Q, m₀ + m₁ + a,
    fun m hm n hn hst hr W hW w => bounds h hij hH
      (hsize (m + Q) (by omega) _ (hm₁ m (by omega))) (hsize n (by omega) _ hW)
      (by omega) (by omega) w (fun x hx => ?_)⟩
  have h1 := (hA m (by omega) n (by omega) hst hr W hW x hx).2 1 zero_le_one
  rw [one_smul] at h1
  exact h1.trans_eq (by ring)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Mixed
end
