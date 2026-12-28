module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Thin.Laplace.Window

/-! # Scaling of the three quadratic costs -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Thin.Laplace

open MeasureTheory

variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω}
  {H Hπ : Site → Ω → ℝ} {C D M ε : ℝ} {V W : Finset Site} {p r : Site → ℝ} {q : ℕ}

/-- A nonnegative input bounded by `M` before the mesh normalization. -/
structure Weights (p : Site → ℝ) (V : Finset Site) (q : ℕ) (ε M : ℝ) : Prop where
  pos : 0 < q
  window : Window V (ε * q)
  nonneg : ∀ i ∈ V, 0 ≤ p i
  le : ∀ i ∈ V, p i ≤ (q : ℝ) ^ (-(5/2:ℝ)) * M

namespace Weights

private theorem scale (h : Weights p V q ε M) :
    ((q : ℝ) ^ (-(5/2:ℝ)) * M)^2 = M^2 / (q:ℝ)^5 := by
  have hq : 0 < (q : ℝ) := by exact_mod_cast h.pos
  rw [mul_pow, ← Real.rpow_mul_natCast hq.le, Nat.cast_two,
    show -(5/2:ℝ) * 2 = -(5:ℝ) by norm_num, Real.rpow_neg hq.le,
    show (q:ℝ) ^ (5:ℝ) = (q:ℝ)^5 by norm_cast, div_eq_mul_inv, mul_comm]

private theorem weighted (h : Weights p V q ε M)
    (f : Site → Site → ℝ) (hf : ∀ i j, 0 ≤ f i j) :
    (∑ i ∈ V, ∑ j ∈ V, p i * p j * f i j) ≤
      M^2 / (q:ℝ)^5 * ∑ i ∈ V, ∑ j ∈ V, f i j := by
  rw [← h.scale, Finset.mul_sum, sq]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj => ?_
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul (h.le i hi) (h.le j hj) (h.nonneg j hj) ((h.nonneg i hi).trans (h.le i hi)))
    (hf i j)

theorem squares (h : Weights p V q ε M) :
    (∑ i ∈ V, p i^2) ≤ 7^3 * ε^3 * M^2 / (q:ℝ)^2 := by
  have hq : 0 < (q : ℝ) := by exact_mod_cast h.pos
  refine (Finset.sum_le_card_nsmul _ _ _ fun i hi =>
    pow_le_pow_left₀ (h.nonneg i hi) (h.le i hi) 2).trans ?_
  rw [nsmul_eq_mul, h.scale]
  refine (mul_le_mul_of_nonneg_right h.window.card (by positivity)).trans_eq ?_
  field_simp

theorem energy (h : Weights p V q ε M) :
    (∑ i ∈ V, ∑ j ∈ V, p i * p j * (1 + ‖i-j‖)⁻¹) ≤
      26 * 7^5 * ε^5 * M^2 := by
  have hq : 0 < (q : ℝ) := by exact_mod_cast h.pos
  refine (h.weighted (fun i j => (1 + ‖i-j‖)⁻¹) (by intros; positivity)).trans ?_
  refine (mul_le_mul_of_nonneg_left h.window.cost (by positivity)).trans_eq ?_
  field_simp

theorem energy_sq (h : Weights p V q ε M) :
    (∑ i ∈ V, ∑ j ∈ V, p i * p j * ((1 + ‖i-j‖)⁻¹)^2) ≤
      26 * 7^4 * ε^4 * M^2 / q := by
  have hq : 0 < (q : ℝ) := by exact_mod_cast h.pos
  refine (h.weighted (fun i j => ((1 + ‖i-j‖)⁻¹)^2) (by intros; positivity)).trans ?_
  refine (mul_le_mul_of_nonneg_left h.window.cost_sq (by positivity)).trans_eq ?_
  field_simp

theorem squares_uniform (h : Weights p V q ε M) :
    (∑ i ∈ V, p i^2) ≤ 7^3 * ε^5 * M^2 := by
  have hq : 0 < (q : ℝ) := by exact_mod_cast h.pos
  have hε : 0 < ε := pos_of_mul_pos_left (one_pos.trans_le h.window.large) hq.le
  refine h.squares.trans ((div_le_iff₀ (by positivity : 0 < (q : ℝ)^2)).mpr ?_)
  calc
    _ ≤ (7^3 * ε^3 * M^2) * (ε * q)^2 :=
      le_mul_of_one_le_right (by positivity) (one_le_pow₀ h.window.large)
    _ = _ := by ring

end Weights


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Thin.Laplace
end
