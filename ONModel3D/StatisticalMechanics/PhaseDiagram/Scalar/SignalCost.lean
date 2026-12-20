module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar.Convolution
import Mathlib.Tactic.Ring

/-! Sum the finite difference estimates for a signed scalar source
and bound their quadratic cost by (6) of continuity/scalar-variance/signal.md. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar

private noncomputable def profile (S : Finset Site) (b : Site → ℝ) (z : Site) :=
  ∑ x ∈ S, |b x| * ((1 + dist x z)^2)⁻¹

private theorem profile_sq (S T : Finset Site) (b : Site → ℝ) :
    (∑ z ∈ T, profile S b z ^ 2) ≤
      520 * ∑ x ∈ S, ∑ y ∈ S, |b x * b y| / (1 + dist x y) := by
  have he (z : Site) : profile S b z ^ 2 = ∑ x ∈ S, ∑ y ∈ S,
      |b x*b y| * (((1+dist x z)^2)⁻¹ * ((1+dist y z)^2)⁻¹) := by
    rw [sq, profile, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rw [abs_mul]
    ac_rfl
  simp_rw [he]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun y _ => ?_
  rw [← Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left (convolution_le T x y) (abs_nonneg _)).trans_eq (by ring)

theorem signal_cost {C : ℝ} (hC : 0 < C) (S T : Finset Site) (b g : Site → ℝ)
    (h : ∀ x : Site, |g x| ≤ C * ∑ z ∈ T, ∑ d : Fin 3,
      |g z - g (z+Pi.single d 1)| / (1+dist x z)^2) :
    2 * (∑ x ∈ S, b x * g x) -
      (∑ z ∈ T, ∑ d : Fin 3, (g z - g (z+Pi.single d 1))^2) ≤
      3 * C^2 * 520 * (∑ x ∈ S, ∑ y ∈ S, |b x*b y| / (1+dist x y)) := by
  let D (z : Site) (d : Fin 3) := g z - g (z+Pi.single d 1)
  have hp : (∑ x ∈ S, b x * g x) ≤
      ∑ z ∈ T, ∑ d : Fin 3, C * profile S b z * |D z d| := by
    calc
      _ ≤ ∑ x ∈ S, |b x| * (C * ∑ z ∈ T, ∑ d : Fin 3, |D z d| / (1+dist x z)^2) := by
        refine Finset.sum_le_sum fun x _ => (le_abs_self _).trans ?_
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (h x) (abs_nonneg _)
      _ = _ := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [profile, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [div_eq_mul_inv]
        ac_rfl
  refine (sub_le_sub (mul_le_mul_of_nonneg_left hp (by norm_num : (0:ℝ) ≤ 2)) le_rfl).trans ?_
  calc
    _ ≤ ∑ z ∈ T, ∑ _d : Fin 3, (C * profile S b z)^2 := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun z _ => ?_
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun d _ => sub_le_iff_le_add.mpr ?_
      rw [← mul_assoc]
      simpa only [sq_abs, D] using two_mul_le_add_sq (C * profile S b z) |D z d|
    _ = 3 * C^2 * ∑ z ∈ T, profile S b z ^ 2 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_ofNat, mul_pow, Finset.mul_sum, mul_assoc]
    _ ≤ _ := by
      rw [mul_assoc (3 * C^2)]
      exact mul_le_mul_of_nonneg_left (profile_sq S T b) (by positivity)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar
