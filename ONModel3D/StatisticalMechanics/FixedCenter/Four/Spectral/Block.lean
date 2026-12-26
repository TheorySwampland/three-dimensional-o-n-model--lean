module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Spectral.Pendant
public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Record.Physical
import Mathlib.Tactic

/-! A weighted difference to the nearest dyadic scale allows arbitrary block radii
in the Gaussian domination estimate. -/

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

/-- A table of edge differences for a block of any side length. -/
theorem block_table (hR : 0 < R) (hR' : R ≤ 2^(k+2)) (x : Λ) :
    ∃ g : Λ × Fin 3 → ℝ, (∀ u : Λ → ℝ,
      block R u x - V⁻¹ * ∑ y, u y =
        ∑ e, g e * (u e.1 - u (Large.target (dyadicProjection k) e))) ∧
      ∑ e, g e ^ 2 ≤ 502 / R := by
  let j := Nat.log 2 R
  have hj : 2 ^ j ≤ R := Nat.pow_log_le_self 2 hR.ne'
  have hk : j ≤ k + 2 := (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp (hj.trans hR')
  have hj' : (R:ℝ) ≤ 2^j * 2 := by
    have h := (Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) R).le
    rw [pow_succ] at h
    exact_mod_cast h
  have h₀ : (0:ℝ) < R := by positivity
  have : NeZero R := ⟨hR.ne'⟩
  obtain ⟨w, hw, hu⟩ := exists_cube_weight hR hR' x
  have h₁ := Domination.carried_block w (by positivity : 0 < 2 ^ j)
  have h₂ := Carried.mean (by positivity) fun v : Fin 3 → Fin R =>
    Domination.carried_full (x + cell k fun i => v i) hk
  have hw' := Domination.size_nonneg w
  have hc := h₁.add (by positivity) h₂ (by positivity)
  have ha : Carried (3 * ((2^j : ℕ) : ℝ) * Domination.size w + 11 * (√((2:ℝ)^j))⁻¹)
      (fun u => block R u x - V⁻¹ * ∑ y, u y) := by
    refine hc.congr fun u => ?_
    simp only [mul_sub, Finset.sum_sub_distrib, hu, block_full, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, card_cube]
    unfold block
    field_simp
    ring
  obtain ⟨g, hg, hg'⟩ := ha
  refine ⟨g,hg,hg'.trans ?_⟩
  have hleft : (3 * ((2^j : ℕ) : ℝ) * Domination.size w)^2 ≤ 9 / R := by
    rw [mul_pow, hw]
    have hj₀ : ((2^j : ℕ) : ℝ) ≤ R := by exact_mod_cast hj
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_left hj₀ (by norm_num : (0:ℝ) ≤ 3)) 2) (by positivity)).trans_eq ?_
    field_simp
    ring
  have hright : (11 * (√((2:ℝ)^j))⁻¹)^2 ≤ 242 / R := by
    rw [mul_pow, inv_pow, Real.sq_sqrt (by positivity)]
    field_simp
    linarith
  simp only [div_eq_mul_inv] at hleft hright ⊢
  nlinarith only [hleft, hright,
    sq_nonneg (3 * ((2^j : ℕ) : ℝ) * Domination.size w - 11 * (√((2:ℝ)^j))⁻¹)]

theorem block_exp {μ : Measure (Λ → Spin N)} [IsProbabilityMeasure μ]
    {A : Set (Spin N → ℝ)} {r : ℝ} {F : Spin N → ℝ}
    (hν : Record.Regular μ A C r) (hC : 0 < C) (hF : F ∈ A)
    (hR : 0 < R) (hR' : R ≤ 2 ^ (k+2)) (x : Λ) (z : ℝ) :
    ∫ ω, Real.exp (z * (block R (fun y => F (ω y)) x - V⁻¹ * ∑ y, F (ω y))) ∂μ ≤
      Real.exp (502*C*z^2 / R) := by
  obtain ⟨g,hg,hg'⟩ := block_table hR hR' x
  have h (ω : Λ → Spin N) : z * (block R (fun y => F (ω y)) x - V⁻¹ * ∑ y, F (ω y)) =
      ∑ e, z * g e * (F (ω e.1) - F (ω (Large.target (dyadicProjection k) e))) := by
    rw [hg (fun y => F (ω y)), Finset.mul_sum]
    simp only [mul_assoc]
  simp only [h]
  refine (hν.edge F hF (fun e => z*g e)).trans (Real.exp_le_exp.mpr ?_)
  simp only [mul_pow, ← Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hg' (sq_nonneg z)) hC.le).trans_eq
    (by ring)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Spectral
end
