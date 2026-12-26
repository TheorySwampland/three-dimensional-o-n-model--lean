module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Pair.Positive
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Limit.Bound

/-! The magnetic profile and the square root of the second harmonic have a common subquadratic growth bound. Here the transfer constant is chosen before both the points and their distance. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Pair

open Filter MeasureTheory QFTInfra.Foundation Threshold Qualification
open Spatial
open scoped Topology
variable {α : Type*} {f : Filter α} {v : α → ℕ}
  {ν : ProbabilityMeasure (SpinConfiguration 2)} {X Y : Point 2}
  {x y : α → Site} {η t : ℝ} {r R : ℕ}
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticePoint)

open Long.Profile (gain)
variable [f.NeBot]

theorem clearance (hx : X ≠ 0) : Clear ![X,(0:Point 2)] (‖X‖/2) := by
  intro i j hij
  have h := half_lt_self (norm_pos_iff.mpr hx)
  fin_cases i <;> fin_cases j <;> simp_all [dist_zero_right,dist_zero_left]

theorem powers (h : Limit.Joint ν η f v) :
    ∃ A : ℝ, 0 < A ∧ ∀ X : Point 2, X ≠ 0 → ‖X‖ ≤ 1 →
      profile ν f v .magnetic X ≤ A * ‖X‖^(-gain η) ∧
      profile ν f v .double X ≤ (A * ‖X‖^(-gain η))^2 := by
  obtain ⟨C,hC,hc⟩ := h.regular
  refine ⟨C*6^(gain η),by positivity,fun X hx hX => ?_⟩
  have ht := half_pos (norm_pos_iff.mpr hx)
  have hs := ht.trans_le (half_le_self (norm_nonneg X))
  let D := C * (((Fintype.card (Fin 2):ℝ)+1)/(‖X‖/2))^(gain η)
  have hd : D = C*6^(gain η) * ‖X‖^(-gain η) := by
    rw [Real.rpow_neg (norm_nonneg X),mul_assoc,← div_eq_mul_inv,
      ← Real.div_rpow (by norm_num : (0:ℝ) ≤ 6) (norm_nonneg X)]
    unfold D
    rw [Fintype.card_fin,Nat.cast_two,show ((2:ℝ)+1)/(‖X‖/2) = 6/‖X‖ by ring]
  rw [← hd]
  have hd' : 0 ≤ D := by unfold D; positivity
  have he (b : Mode) := Limit.upper_along h hc ht (by linarith only [hX,hs]) (labels b)
    (distinct hx) (clearance hx)
  constructor
  · refine (he .magnetic).trans_eq ?_
    rw [scale,Fin.prod_univ_two]
    exact Real.mul_self_sqrt hd'
  refine (he .double).trans_eq ?_
  rw [scale,Fin.prod_univ_two,sq]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Pair
end
