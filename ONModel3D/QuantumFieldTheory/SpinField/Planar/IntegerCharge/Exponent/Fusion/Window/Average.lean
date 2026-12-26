module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Window.Setup

/-! Averages of pairs of windows preserve affine combinations.
For inequalities only the nodes with nonzero weight need to lie
in the specified sets. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Window

open Estimate (Pair)

variable {k : ℕ} {W V : Plan} {E D : Set Pair} {A B : Pair → Pair → ℝ}

theorem avg_const (k : ℕ) (W V : Plan) (c : ℝ) :
    avg k W V (fun _ _ => c) = c := by
  simp only [avg,← Finset.sum_mul,← Finset.mul_sum,Plan.mass,mul_one,one_mul]

theorem avg_map (k : ℕ) (W V : Plan) (A : Pair → Pair → ℝ) (c d : ℝ) :
    avg k W V (fun x y => c * A x y + d) = c * avg k W V A + d := by
  conv_rhs => rw [← avg_const k W V d]
  simp only [avg,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem avg_le (hw : W.Inside k E) (hv : V.Inside k D)
    (h : ∀ x ∈ E, ∀ y ∈ D, A x y ≤ B x y) :
    avg k W V A ≤ avg k W V B := by
  refine Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => ?_
  by_cases hu : W.w i = 0
  · simp [hu]
  by_cases ht : V.w j = 0
  · simp [ht]
  exact mul_le_mul_of_nonneg_left (h _ (hw i hi hu) _ (hv j hj ht))
    (mul_nonneg (W.nonneg i hi) (V.nonneg j hj))

theorem avg_between (hw : W.Inside k E) (hv : V.Inside k D) {a b : ℝ}
    (h : ∀ x ∈ E, ∀ y ∈ D, a < A x y ∧ A x y < b) :
    a ≤ avg k W V A ∧ avg k W V A ≤ b := by
  rw [← avg_const k W V a,← avg_const k W V b]
  exact ⟨avg_le hw hv fun x hx y hy => (h x hx y hy).1.le,
    avg_le hw hv fun x hx y hy => (h x hx y hy).2.le⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Window
