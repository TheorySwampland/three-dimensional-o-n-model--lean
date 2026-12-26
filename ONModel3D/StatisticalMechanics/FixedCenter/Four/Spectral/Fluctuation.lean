module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Spectral.Block
import Mathlib.Tactic

/-! Subgaussian estimate for the centered fluctuations of the unconditioned
pendant coordinates. The test on a given pendant omits only that same pendant. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Spectral

open MeasureTheory LeeYang PhaseDiagram Moderate
open scoped Matrix

variable {I T : Type} [Fintype I] [Fintype T] {N : ℕ+} {a b : Fin N}

open Information
open Record (lattice readings continuous_dyadicAction)
open Precise (Config History posterior record)
open Variance (Tame)
variable {β s h p C D ε : ℝ} {k R : ℕ}
local notation "Λ" => DyadicTorus k
local notation "V" => (Fintype.card (DyadicTorus k) : ℝ)

open Domination (block cell card_cube Carried size_sq exists_cube_weight block_full)
open Compare (continuous_coordinate abs_coordinate_le response)

def ordinary {H : Config T N → ℝ} (hH : Continuous H) : Expectation (Config T N) where
  val := mean H
  map_const := LayerBridge.Capacity.mean_const hH
  map_add hF hG := LayerBridge.Capacity.mean_add H hF hG hH
  map_mul c {F} _ := LayerBridge.Capacity.mean_const_mul H F c
  map_pos {F} hF h := by
    have := Record.law_probability hH
    rw [Record.mean_eq_integral]
    exact (Expectation.prior (Record.law H)).pos hF h
  map_le := LayerBridge.Capacity.mean_mono hH

private theorem chord {x : ℝ} (hx : |x| ≤ 2) (z : ℝ) :
    Real.exp (z*x) ≤ Real.cosh (2*z) + Real.sinh (2*z) / 2 * x := by
  have h := abs_le.mp hx
  have hc := convexOn_exp.2 (Set.mem_univ (2*z)) (Set.mem_univ (-(2*z)))
    (show 0 ≤ (2+x)/4 by linarith) (show 0 ≤ (2-x)/4 by linarith)
    (by ring : (2+x)/4 + (2-x)/4 = 1)
  simp only [smul_eq_mul, show (2+x)/4*(2*z) + (2-x)/4 * -(2*z) = z*x by ring] at hc
  rw [Real.cosh_eq, Real.sinh_eq]
  exact hc.trans_eq (by ring)

theorem noise_step (β s h : ℝ) (x : Λ) {G : Config Λ N → ℝ} (hc : Continuous G)
    (hG : ∀ σ, 0 ≤ G σ) (hi : ∀ σ t, G (Function.update σ (.inr x) t) = G σ) (z : ℝ) :
    mean (dyadicAction β a b k s h) (fun τ => Real.exp (z*noise a b s h ∅ x τ) * G τ) ≤
      Real.exp (2*z^2) * mean (dyadicAction β a b k s h) G := by
  let E := ordinary (continuous_dyadicAction β a b k s h)
  let Z := noise a b s h ∅ x
  have hZ : Continuous Z := continuous_noise a b s h ∅ x
  have hz : E (fun τ => G τ * Z τ) = 0 := by
    simp only [Z, noise, Finset.notMem_empty, ↓reduceIte, mul_sub]
    have hval : E (fun τ => G τ * tip b x τ) = E (fun τ => G τ * drift a b s h x τ) :=
      Compare.mean_leaf β (dyadicProjection k) s h (continuous_coordinate b) hc hi
    erw [E.sub (hc.mul (continuous_tip b x)) (hc.mul (continuous_drift a b s h x)), hval, sub_self]
  have ha := hc.const_mul (Real.cosh (2*z))
  have hb := (show Continuous (fun τ => G τ * Z τ) from hc.mul hZ).const_mul (Real.sinh (2*z)/2)
  have h0 : E (fun τ => Real.exp (z*Z τ) * G τ) ≤
      E (fun τ => Real.cosh (2*z) * G τ + Real.sinh (2*z)/2 * (G τ * Z τ)) := by
    refine E.mono ((hZ.const_mul _).rexp.mul hc) (ha.add hb) (fun τ => ?_)
    exact (mul_le_mul_of_nonneg_right (chord (abs_noise a b s h ∅ x τ) z) (hG τ)).trans_eq
      (by dsimp only [Z]; ring)
  rw [E.add ha hb, E.mul _ hc, E.mul _ (F := fun τ => G τ * Z τ) (hc.mul hZ), hz, mul_zero, add_zero] at h0
  refine h0.trans (mul_le_mul_of_nonneg_right ?_ (E.const_le hc hG))
  exact (Real.cosh_le_exp_half_sq _).trans_eq (by congr 1; ring)

theorem noise_sum (a b : Fin N) (β s h : ℝ) (q : Λ → ℝ) (U : Finset Λ) :
    mean (dyadicAction β a b k s h) (fun τ =>
      Real.exp (∑ x ∈ U, q x * noise a b s h ∅ x τ)) ≤ Real.exp (2 * ∑ x ∈ U, q x ^ 2) := by
  induction U using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, mul_zero, Real.exp_zero,
      LayerBridge.Capacity.mean_const (continuous_dyadicAction β a b k s h)]
    exact le_rfl
  | insert x U hx ih =>
    let G (τ : Config Λ N) := Real.exp (∑ y ∈ U, q y * noise a b s h ∅ y τ)
    have hc : Continuous G :=
      (continuous_finsetSum _ fun y _ => (continuous_noise a b s h ∅ y).const_mul _).rexp
    have hi (τ : Config Λ N) (t : Spin N) : G (Function.update τ (.inr x) t) = G τ := by
      unfold G
      congr 1
      refine Finset.sum_congr rfl fun y hy => ?_
      have hxy : (Sum.inr y : Vertex Λ) ≠ .inr x := fun he =>
        hx ((Sum.inr_injective he : y = x) ▸ hy)
      simp only [noise, tip, drift, Function.update_of_ne hxy, Function.update_of_ne Sum.inl_ne_inr]
    simp only [Finset.sum_insert hx, mul_add (2:ℝ), Real.exp_add]
    exact (noise_step (a := a) (b := b) β s h x hc (fun _ => (Real.exp_pos _).le) hi (q x)).trans
      (mul_le_mul_of_nonneg_left ih (Real.exp_pos _).le)

theorem noise_exp (a b : Fin N) (β s h : ℝ) (hR : 0 < R) (hR' : R ≤ 2^(k+2)) (x : Λ) (z : ℝ) :
    mean (dyadicAction β a b k s h) (fun τ =>
      Real.exp (z * block R (fun y => noise a b s h ∅ y τ) x)) ≤ Real.exp (2*z^2/R) := by
  obtain ⟨w, hw, hu⟩ := exists_cube_weight hR hR' x
  rw [size_sq] at hw
  have ha := noise_sum a b β s h (fun y => z * w y) Finset.univ
  simp only [mul_assoc, ← Finset.mul_sum, hu, mul_pow, hw] at ha
  refine ha.trans (Real.exp_le_exp.mpr ?_)
  have h₁ : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have h₂ : (1 : ℝ) ≤ (R:ℝ)^2 := one_le_pow₀ h₁
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_left h₂ (sq_nonneg z)]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Spectral
end
