module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Sign.Average
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Projection.Drift
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Algebra.Order.Ring.Pow

/-! The gradient form of one hidden sign expanded in powers of the action. The
weight is the product of the hidden coordinate with a weighted sum of all
hidden coordinates, uniform-phase-diagram/center/sign.md, lines 112–121. A
change of one sign supplies the second power of its coordinate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Sign

open MeasureTheory MvPolynomial LeeYang PhaseDiagram
open Projection (Poly ev visible outside mem_outside rot ev_add ev_sub ev_mul ev_sum ev_C ev_X ev_pow
  ev_smul continuous_ev read inner_read inner_drop integral_ev_neg integral_ev_smul integral_ev_sum
  integral_visible_rot integral_congr_ev integrable_ev integral_abs_mul_le norm_read_rot_le evC
  rot_visible totalDegree_pderiv_le totalDegree_rot_le visible_pderiv)
open scoped InnerProductSpace

variable {I : Type} [Fintype I] [DecidableEq I] {N : ℕ+} {a : Fin N} {φ ψ S : Poly I N}
  {c : I → ℝ} {s : ℝ}

/-- One term of the weighted gradient form. -/
def band (a : Fin N) (c : I → ℝ) (S : Poly I N) (D : ℕ) (φ ψ : Poly I N) : ℝ :=
  (D.factorial : ℝ)⁻¹ * ∑ i, ∑ k ∈ outside a a,
    ∫ σ, ev (X (i, a) * (loadPoly a c * (pderiv (i, k) φ * pderiv (i, k) ψ)) * S ^ D) σ ∂prior I N

/-- The adjoint of one term. -/
def drop (a : Fin N) (c : I → ℝ) (S : Poly I N) (D : ℕ) (ψ : Poly I N) : Poly I N :=
  -((D.factorial : ℝ)⁻¹ • ∑ i, ∑ k ∈ outside a a,
    rot a k (Pi.single i 1) (loadPoly a c * pderiv (i, k) ψ * S ^ D))

theorem inner_drop (S : Poly I N) (D : ℕ) (hφ : φ ∈ visible I a a) (ψ : Poly I N) :
    ⟪read φ, read (drop a c S D ψ)⟫_ℝ = band a c S D φ ψ := by
  rw [inner_read]
  simp only [← ev_mul]
  rw [drop, mul_neg, integral_ev_neg, mul_smul_comm, integral_ev_smul, Finset.mul_sum,
    integral_ev_sum, band, ← mul_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, integral_ev_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [integral_visible_rot (mem_outside.mp hk).1 hφ, neg_neg]
  exact integral_congr_ev fun σ => by simp only [ev_mul]; ring

omit [DecidableEq I] in
theorem band_comm (S : Poly I N) (D : ℕ) (φ ψ : Poly I N) :
    band a c S D φ ψ = band a c S D ψ φ := by
  simp only [band, mul_comm (pderiv _ φ)]

omit [DecidableEq I] in
theorem totalDegree_loadPoly (c : I → ℝ) : (loadPoly a c).totalDegree ≤ 1 :=
  totalDegree_finsetSum_le fun i _ => (totalDegree_mul _ _).trans (by
    rw [totalDegree_C, zero_add, totalDegree_X])

theorem totalDegree_drop {d l : ℕ} (hS : S.totalDegree ≤ d) (D : ℕ) (hψ : ψ.totalDegree ≤ l) :
    (drop a c S D ψ).totalDegree ≤ l + D * d := by
  rw [drop, totalDegree_neg]
  refine (totalDegree_smul_le _ _).trans (totalDegree_finsetSum_le fun i _ =>
    totalDegree_finsetSum_le fun k hk => ?_)
  refine (totalDegree_rot_le (mem_outside.mp hk).1.symm _ _).trans ((totalDegree_mul _ _).trans ?_)
  refine add_le_add ?_ ((totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ hS))
  rcases Nat.eq_zero_or_pos ψ.totalDegree with h | h
  · rw [totalDegree_eq_zero_iff_eq_C.mp h, pderiv_C, mul_zero, totalDegree_zero]
    exact Nat.zero_le _
  · have h1 := totalDegree_pderiv_le (i, k) ψ
    have h2 := totalDegree_loadPoly (a := a) c
    have h3 := totalDegree_mul (loadPoly a c) (pderiv (i, k) ψ)
    omega

/-- The change of the hidden sign at one site. -/
def toggle (a : Fin N) (i : I) : (I → Spin N) → I → Spin N := flip a (Pi.mulSingle i (-1))

omit [Fintype I] in
theorem toggle_hidden (i j : I) (σ : I → Spin N) :
    (toggle a i σ j).val a = if j = i then -(σ j).val a else (σ j).val a := by
  rw [toggle, flip_hidden]
  by_cases h : j = i
  · subst h
    simp [unit]
  · simp [h]

/-- A bound for the action and its change under one hidden sign. -/
structure Steady (a : Fin N) (S : Poly I N) (s : ℝ) : Prop where
  one_le : 1 ≤ s
  abs_le : ∀ σ : I → Spin N, |ev S σ| ≤ s
  change_le : ∀ (i : I) (σ : I → Spin N), |ev S σ - ev S (toggle a i σ)| ≤ 2 * s * |(σ i).val a|

omit [Fintype I] in
theorem Steady.pow_change (hS : Steady a S s) (D : ℕ) (i : I) (σ : I → Spin N) :
    |ev S σ ^ D - ev S (toggle a i σ) ^ D| ≤ 2 * (D * s ^ D) * |(σ i).val a| := by
  have h0 : 0 ≤ s := zero_le_one.trans hS.one_le
  rcases Nat.eq_zero_or_pos D with hD | hD
  · subst hD
    simp
  refine (abs_pow_sub_pow_le _ _ _).trans ?_
  have h1 : max |ev S σ| |ev S (toggle a i σ)| ^ (D - 1) ≤ s ^ (D - 1) :=
    pow_le_pow_left₀ (le_max_of_le_left (abs_nonneg _)) (max_le (hS.abs_le _) (hS.abs_le _)) _
  calc |ev S σ - ev S (toggle a i σ)| * D * max |ev S σ| |ev S (toggle a i σ)| ^ (D - 1)
      ≤ 2 * s * |(σ i).val a| * D * s ^ (D - 1) :=
        mul_le_mul (mul_le_mul_of_nonneg_right (hS.change_le i σ) (Nat.cast_nonneg D)) h1
          (by positivity) (by positivity)
    _ = 2 * (D * s ^ (D - 1 + 1)) * |(σ i).val a| := by ring
    _ = _ := by rw [Nat.sub_add_cancel hD]

/-- Two hidden coordinates times a visible reading and a power of the action. -/
theorem abs_pair_le (hS : Steady a S s) (D : ℕ) (i j : I) {U : Poly I N} (hU : U ∈ visible I a a) :
    |∫ σ, ev (X (i, a) * (X (j, a) * U) * S ^ D) σ ∂prior I N| ≤
      (D + 1) * s ^ D * ∫ σ, (σ i).val a ^ 2 * |ev U σ| ∂prior I N := by
  have h0 : 0 ≤ s := zero_le_one.trans hS.one_le
  have hx (i : I) : Continuous fun σ : I → Spin N => (σ i).val a :=
    (continuous_ev (X (i, a))).congr fun σ => ev_X _ σ
  have hc : Continuous fun σ : I → Spin N => (σ i).val a ^ 2 * |ev U σ| :=
    ((hx i).pow 2).mul (continuous_ev U).abs
  have hi := integrable_of_continuous hc
  rw [← integral_const_mul]
  by_cases hj : j = i
  · subst hj
    refine (abs_integral_le_integral_abs).trans (integral_mono (integrable_ev _).abs
      (hi.const_mul _) fun σ => ?_)
    dsimp only
    rw [ev_mul, ev_mul, ev_mul, ev_X, ev_pow, abs_mul, abs_pow, ← mul_assoc, ← sq, abs_mul,
      abs_of_nonneg (sq_nonneg _), mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have h1 := pow_le_pow_left₀ (abs_nonneg _) (hS.abs_le σ) D
    have h2 : 0 ≤ (D : ℝ) * s ^ D := by positivity
    linarith only [h1, h2]
  · let G := ev (X (i, a) * (X (j, a) * U) * S ^ D)
    have h1 : ∫ σ, G (toggle a i σ) ∂prior I N = ∫ σ, G σ ∂prior I N := integral_flip _ G
    have h2 (σ : I → Spin N) : G σ + G (toggle a i σ) =
        (σ i).val a * ((σ j).val a * ev U σ) * (ev S σ ^ D - ev S (toggle a i σ) ^ D) := by
      have hu : ev U (toggle a i σ) = ev U σ := blind_ev hU _ σ
      simp only [G, ev_mul, ev_pow, ev_X, hu, toggle_hidden, ite_true, hj, ite_false]
      ring
    have i1 : Integrable G (prior I N) := integrable_ev _
    have i2 : Integrable (fun σ => G (toggle a i σ)) (prior I N) :=
      integrable_of_continuous ((continuous_ev _).comp (continuous_flip _))
    have h3 : ∫ σ, G σ ∂prior I N = ∫ σ, (G σ + G (toggle a i σ)) / 2 ∂prior I N := by
      rw [integral_div, integral_add i1 i2, h1, add_self_div_two]
    change |∫ σ, G σ ∂prior I N| ≤ _
    rw [h3]
    refine (abs_integral_le_integral_abs).trans (integral_mono ((i1.add i2).div_const 2).abs
      (hi.const_mul _) fun σ => ?_)
    dsimp only
    rw [h2, abs_div, abs_two, abs_mul, abs_mul, abs_mul]
    have h4 : |(σ j).val a| ≤ 1 := abs_hidden_le σ j
    have h5 := hS.pow_change D i σ
    have h6 : (0 : ℝ) ≤ |(σ i).val a| * |ev U σ| := by positivity
    have h7 : (0 : ℝ) ≤ s ^ D * ((σ i).val a ^ 2 * |ev U σ|) := by positivity
    rw [div_le_iff₀ two_pos]
    calc |(σ i).val a| * (|(σ j).val a| * |ev U σ|) * |ev S σ ^ D - ev S (toggle a i σ) ^ D|
        ≤ |(σ i).val a| * (1 * |ev U σ|) * (2 * (D * s ^ D) * |(σ i).val a|) := by
          refine mul_le_mul ?_ h5 (abs_nonneg _) (by positivity)
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h4 (abs_nonneg _))
            (abs_nonneg _)
      _ = 2 * (D * s ^ D) * ((σ i).val a ^ 2 * |ev U σ|) := by
          rw [← sq_abs ((σ i).val a)]
          ring
      _ ≤ _ := by linarith only [h7]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Sign
end
