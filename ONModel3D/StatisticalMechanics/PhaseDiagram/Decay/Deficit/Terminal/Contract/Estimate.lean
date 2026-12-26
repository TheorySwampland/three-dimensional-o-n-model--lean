module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Contract.Direction

/-! High-moment estimate after combining the untouched factorial gain with the
small mixed cumulants. This is the summation in slow/fold.md following (10). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Contract

open Finset Table.Partition Table.Symmetric

variable {r b m v k : ℕ} {V : Type} [Fintype V] [DecidableEq V]
    {L : (Fin b → V) → ℝ} {K : Family (Slot m b) V}

/-- The coefficient of the moment order in the exponent after symmetrizing. -/
def slope (b : ℕ) : ℝ := 0.30*b - gain b

theorem term_cost (hr : 1 ≤ r) (hv : v ≤ r) (hk : k ≤ m*b) :
    (v:ℝ)^v * (((r:ℝ)^(-100:ℝ))^v * ((r:ℝ)^((0.30:ℝ)*k+0.002*r) *
      (48^m * (r:ℝ)^(-gain b*m+2*v)))) ≤
      48^m * (r:ℝ)^(slope b*m+0.002*r) := by
  have hr₁ : (1:ℝ) ≤ r := by exact_mod_cast hr
  have hr₀ := zero_lt_one.trans_le hr₁
  have hk₁ : (k:ℝ) ≤ m*b := by exact_mod_cast hk
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg v)
    (Nat.cast_le.mpr hv : (v:ℝ) ≤ r) v) (by positivity :
      0 ≤ ((r:ℝ)^(-100:ℝ))^v * ((r:ℝ)^((0.30:ℝ)*k+0.002*r) *
        (48^m*(r:ℝ)^(-gain b*m+2*v))))).trans ?_
  rw [mul_left_comm _ ((48:ℝ)^m),mul_left_comm _ ((48:ℝ)^m),
    mul_left_comm _ ((48:ℝ)^m),← Real.rpow_mul_natCast hr₀.le,← Real.rpow_natCast (r:ℝ) v]
  simp only [← Real.rpow_add hr₀]
  refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hr₁ ?_) (by positivity)
  unfold slope
  nlinarith [Nat.cast_nonneg (α := ℝ) v]

theorem term_bound (hr : 1 ≤ r) (hm : r ≤ 4*m) (hm' : m*b ≤ r)
    (hL : Direction r L) (hK : Mixed K ((r:ℝ)^(-100:ℝ)))
    (A : Finset (Slot m b)) (Z : (↥(Aᶜ) → V) → ℝ)
    (hs : IsSymmetric Z) (hz : size Z ≤ (r:ℝ)^((0.30:ℝ)*#(Aᶜ)+0.002*r)) :
    |∑ x : Slot m b → V, Table.Symmetric.power L x * Z (fun a => x a.val) *
      expo (cross Prod.fst (coefficients K x)) A| ≤
        48^m * (r:ℝ)^(slope b*m+0.002*r) := by
  have hv : #(Aᶜ) ≤ m*b := by simpa [Slot] using card_le_univ (Aᶜ)
  have hv' : #A ≤ m*b := by simpa [Slot] using card_le_univ A
  have hm₀ : m ≤ r := (Nat.le_mul_of_pos_right _ hL.low).trans hm'
  refine (mixed_bound hK (by positivity) hs hL.unit).trans
    (le_trans ?_ (term_cost hr (hv'.trans hm') hv))
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul hz (hL.free hr hm hm₀ A) (size_nonneg _) (by positivity))
    (by positivity)) (by positivity)

theorem sum_bound (hr : 1 ≤ r) (hm : r ≤ 4*m) (hm' : m*b ≤ r)
    (hL : Direction r L) (hK : Mixed K ((r:ℝ)^(-100:ℝ)))
    (Z : Family (Slot m b) V) (hs : ∀ A, IsSymmetric (Z A))
    (hz : ∀ A, size (Z A) ≤ (r:ℝ)^((0.30:ℝ)*#A+0.002*r)) :
    |∑ x : Slot m b → V, Table.Symmetric.power L x *
      ∑ A : Finset (Slot m b), Z (Aᶜ) (fun a => x a.val) *
        expo (cross Prod.fst (coefficients K x)) A| ≤
      384^m * (r:ℝ)^(slope b*m+0.002*r) := by
  simp only [mul_sum,← mul_assoc]
  rw [sum_comm]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun A _ =>
    term_bound hr hm hm' hL hK A _ (hs _) (hz _)).trans ?_)
  rw [sum_const,card_univ,Fintype.card_finset,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,
    nsmul_eq_mul]
  push_cast
  rw [← mul_assoc,mul_comm m b,pow_mul,← mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
    (show (2:ℝ)^b * 48 ≤ 384 by
      have := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hL.high
      linarith) _) (by positivity)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Contract
end
