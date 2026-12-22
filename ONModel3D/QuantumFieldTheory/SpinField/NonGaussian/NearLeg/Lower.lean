module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.NearLeg.Power
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Reducing to lower moments without normalizing the functional. In
particular, the remote endpoint factor Z in a separated moment appears
with exponent 1/m in the first moment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.NearLeg

open Encounter
open scoped Classical

variable {Ω : Type*} {A : Finset Site} {k m R : ℕ} {K ρ T U Z : ℝ}
  {w : Site → Ω → ℝ} {W : (Ω → ℝ) →ₗ[ℝ] ℝ}

private theorem lower_point {x : ℝ} (hx : 0 ≤ x) (hT : 0 < T) (hk : k ≤ m) :
    T^m * x^k ≤ T^m * T^k + T^k * x^m := by
  rcases le_total x T with ht | ht
  · exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx ht _) (by positivity)).trans
      (le_add_of_nonneg_right (by positivity))
  refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [pow_add, pow_add]
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hT.le ht d)
      (by positivity : 0 ≤ T^k)) (by positivity : 0 ≤ x^k)).trans_eq ?_
  ring

theorem lower_moment (hW : Monotone W) {F : Ω → ℝ} (hF : 0 ≤ F)
    (hT : 0 < T) (hk : k ≤ m) (h : W (F^m) ≤ K*T^m) :
    W (F^k) ≤ (W 1 + K)*T^k := by
  have hu : T^m • (F^k) ≤ (T^m*T^k) • (1 : Ω → ℝ) + T^k • (F^m) := by
    intro s
    simpa only [Pi.smul_apply, Pi.pow_apply, Pi.add_apply, Pi.one_apply, smul_eq_mul,
      mul_one] using lower_point (hF s) hT hk
  have hv := hW hu
  simp only [map_smul,map_add,smul_eq_mul] at hv
  apply le_of_mul_le_mul_left _ (pow_pos hT m)
  refine hv.trans ((add_le_add le_rfl (mul_le_mul_of_nonneg_left h
    (by positivity : 0 ≤ T^k))).trans_eq ?_)
  ring

private theorem power_eq (hm : 0 < m) (hR : 0 < R) (hZ : 0 < Z) :
    K * (Z * ((R:ℝ)^ρ * U)^m) * (R:ℝ)^((3-ρ)*m) =
      K * (Z^(1 / (m:ℝ)) * ((R:ℝ)^3 * U))^m := by
  have hr : 0 < (R:ℝ) := by positivity
  have hz : (Z^(1 / (m:ℝ)))^m = Z := by
    rw [one_div, ← Real.rpow_natCast, Real.rpow_inv_rpow hZ.le (by positivity)]
  have ht : (R:ℝ)^(3-ρ) * (R:ℝ)^ρ = (R:ℝ)^3 := by
    rw [← Real.rpow_add hr, sub_add_cancel]
    simp
  rw [Real.rpow_mul_natCast hr.le, mul_pow (Z ^ _), hz, ← ht,
    mul_pow ((R:ℝ)^ρ), mul_pow ((R:ℝ)^(3-ρ) * _), mul_pow ((R:ℝ)^(3-ρ))]
  ring

/-- The scale is fixed before choosing the sample space. This permits
approximation of a continuous path law by different finite laws. -/
theorem Scale.lower {L : ℕ} (s : Scale m ρ L K) (hm : 0 < m)
    (hR : 0 < R) (hA : A ⊆ box R) (hU : 0 < U) (hZ : 0 < Z) (hW : Monotone W)
    (hw : Marked W w A m R ρ (Z * ((R:ℝ)^ρ * U)^m)) (hk : k ≤ m) :
    W ((∑ x ∈ A, w x)^k) ≤
      (W 1 + K * (L:ℝ)^((3-ρ)*m)) * (Z^(1 / (m:ℝ)) * ((R:ℝ)^3 * U))^k := by
  have hh := s.box_power hm (by positivity : 0 ≤ Z * ((R:ℝ)^ρ * U)^m) hW hw hR hA
  rw [power_eq hm hR hZ] at hh
  exact lower_moment hW (Finset.sum_nonneg hw.nonneg) (by positivity) hk hh

/-- For k = 3 this gives the shell moment. For k = 1 the only
dependence on the extra remote factor is its m-th root. -/
theorem marked_lower (hm : 0 < m) (hg : 3 < (3-ρ) * (m : ℝ)) :
    ∃ K : ℝ, 0 < K ∧
      ∀ {A : Finset Site} {R : ℕ} {U Z : ℝ} {W : (Ω → ℝ) →ₗ[ℝ] ℝ} {w : Site → Ω → ℝ},
      0 < R → A ⊆ box R → 0 < U → 0 < Z → Monotone W →
      Marked W w A m R ρ (Z * ((R:ℝ)^ρ * U)^m) →
      ∀ k ≤ m, W ((∑ x ∈ A, w x)^k) ≤
        (W 1 + K) * (Z^(1 / (m:ℝ)) * ((R:ℝ)^3 * U))^k := by
  obtain ⟨K,hK,h⟩ := marked_power (Ω := Ω) hm hg
  refine ⟨K,hK,?_⟩
  intro A R U Z W w hR hA hU hZ hW hw k hk
  have hh := h hR hA (by positivity : 0 ≤ Z * ((R:ℝ)^ρ * U)^m) hW hw
  rw [power_eq hm hR hZ] at hh
  exact lower_moment hW (Finset.sum_nonneg hw.nonneg) (by positivity) hk hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.NearLeg
end
