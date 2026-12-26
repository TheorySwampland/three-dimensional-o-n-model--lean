module

public import ONModel3D.StatisticalMechanics.Cylinder.Ghost.Definition
import Mathlib.Tactic

/-! Expansion by degree of the action, as in Large.Sign.Band. The
external field gives one hidden coordinate. Flipping its sign recovers
a quadratic weight even when there is no second hidden factor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Ghost

open FixedCenter.Large
open FixedCenter.Large.Sign (integrable_of_continuous Steady toggle integral_flip blind_ev toggle_hidden continuous_flip)
open MeasureTheory MvPolynomial LeeYang PhaseDiagram
open Projection (Poly ev visible outside mem_outside rot ev_add ev_sub ev_mul ev_sum ev_C ev_X ev_pow
  ev_smul continuous_ev read inner_read integral_ev_neg integral_ev_smul integral_ev_sum
  integral_visible_rot integral_congr_ev integrable_ev integral_abs_mul_le norm_read_rot_le evC
  rot_visible totalDegree_pderiv_le totalDegree_rot_le visible_pderiv)
open scoped InnerProductSpace

variable {I : Type} [Fintype I] [DecidableEq I] {N : ℕ+} {a : Fin N} {φ ψ S : Poly I N}
  {s : ℝ}

/-- One term of the weighted gradient form. -/
def band (a : Fin N) (S : Poly I N) (D : ℕ) (φ ψ : Poly I N) : ℝ :=
  (D.factorial : ℝ)⁻¹ * ∑ i, ∑ k ∈ outside a a,
    ∫ σ, ev (X (i, a) * ((pderiv (i, k) φ * pderiv (i, k) ψ)) * S ^ D) σ ∂prior I N

/-- The adjoint of one term. -/
def drop (a : Fin N) (S : Poly I N) (D : ℕ) (ψ : Poly I N) : Poly I N :=
  -((D.factorial : ℝ)⁻¹ • ∑ i, ∑ k ∈ outside a a,
    rot a k (Pi.single i 1) (pderiv (i, k) ψ * S ^ D))

theorem inner_drop (S : Poly I N) (D : ℕ) (hφ : φ ∈ visible I a a) (ψ : Poly I N) :
    ⟪read φ, read (drop a S D ψ)⟫_ℝ = band a S D φ ψ := by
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
    band a S D φ ψ = band a S D ψ φ := by
  simp only [band, mul_comm (pderiv _ φ)]

theorem totalDegree_drop {d l : ℕ} (hS : S.totalDegree ≤ d) (D : ℕ) (hψ : ψ.totalDegree ≤ l) :
    (drop a S D ψ).totalDegree ≤ l + D * d := by
  rw [drop, totalDegree_neg]
  refine (totalDegree_smul_le _ _).trans (totalDegree_finsetSum_le fun i _ =>
    totalDegree_finsetSum_le fun k hk => ?_)
  refine (totalDegree_rot_le (mem_outside.mp hk).1.symm _ _).trans ((totalDegree_mul _ _).trans ?_)
  refine add_le_add ?_ ((totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ hS))
  exact (totalDegree_pderiv_le (i, k) ψ).trans ((Nat.sub_le _ 1).trans hψ)

theorem abs_single_le (hS : Steady a S s) (D : ℕ) (i : I) {U : Poly I N} (hU : U ∈ visible I a a) :
    |∫ σ, ev (X (i, a) * U * S ^ D) σ ∂prior I N| ≤
      (D + 1) * s ^ D * ∫ σ, (σ i).val a ^ 2 * |ev U σ| ∂prior I N := by
  have h0 : 0 ≤ s := zero_le_one.trans hS.one_le
  have hx (i : I) : Continuous fun σ : I → Spin N => (σ i).val a :=
    (continuous_ev (X (i, a))).congr fun σ => ev_X _ σ
  have hc : Continuous fun σ : I → Spin N => (σ i).val a ^ 2 * |ev U σ| :=
    ((hx i).pow 2).mul (continuous_ev U).abs
  have hi := integrable_of_continuous hc
  rw [← integral_const_mul]
  let G := ev (X (i, a) * U * S ^ D)
  have h1 : ∫ σ, G (toggle a i σ) ∂prior I N = ∫ σ, G σ ∂prior I N := integral_flip _ G
  have h2 (σ : I → Spin N) : G σ + G (toggle a i σ) =
      (σ i).val a * ev U σ * (ev S σ ^ D - ev S (toggle a i σ) ^ D) := by
    have hu : ev U (toggle a i σ) = ev U σ := blind_ev hU _ σ
    simp only [G, ev_mul, ev_pow, ev_X, hu, toggle_hidden, ite_true]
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
  rw [h2, abs_div, abs_two, abs_mul, abs_mul]
  rw [div_le_iff₀ two_pos]
  have h7 : (0 : ℝ) ≤ s ^ D * ((σ i).val a ^ 2 * |ev U σ|) := by positivity
  calc |(σ i).val a| * |ev U σ| * |ev S σ ^ D - ev S (toggle a i σ) ^ D|
      ≤ |(σ i).val a| * |ev U σ| * (2 * (D * s ^ D) * |(σ i).val a|) :=
        mul_le_mul_of_nonneg_left (hS.pow_change D i σ) (by positivity)
    _ = 2 * (D * s ^ D) * ((σ i).val a ^ 2 * |ev U σ|) := by
        rw [← sq_abs ((σ i).val a)]
        ring
    _ ≤ _ := by linarith only [h7]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Ghost
end
