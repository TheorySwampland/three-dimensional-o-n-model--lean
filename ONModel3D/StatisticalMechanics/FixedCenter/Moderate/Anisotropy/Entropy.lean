module

public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Anisotropy.Joint
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Tactic.Linarith

/-! The Gaussian variables carry an information about the spins of the size of
the anisotropy. This is the variational inequality for the relative entropy
of the joint law with respect to the product law, critical-state/work/moderate.md,
section three, item 7. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Anisotropy

open MeasureTheory LeeYang

variable {N : ℕ+} {I K : Type} [Fintype I] [Fintype K]
  {H : (I → Spin N) → ℝ} {z : K → (I → Spin N) → ℝ} {s : ℝ}


/-- The tangent form of the inequality of Jensen for a density which need not be normalized. -/
theorem integral_mul_le_of_exp {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} {ρ φ : Ω → ℝ}
    {c : ℝ} (hρ : ∀ x, 0 ≤ ρ x) (h0 : Integrable ρ Q) (h1 : Integrable (fun x => φ x * ρ x) Q)
    (h2 : Integrable (fun x => Real.exp (φ x) * ρ x) Q)
    (h : ∫ x, Real.exp (φ x) * ρ x ∂Q ≤ Real.exp c * ∫ x, ρ x ∂Q) :
    ∫ x, φ x * ρ x ∂Q ≤ c * ∫ x, ρ x ∂Q := by
  have hl : ∫ x, Real.exp c * (φ x * ρ x + (1 - c) * ρ x) ∂Q ≤
      ∫ x, Real.exp (φ x) * ρ x ∂Q := by
    refine integral_mono ((h1.add (h0.const_mul _)).const_mul _) h2 fun x => ?_
    have he : Real.exp c * (φ x + (1 - c)) ≤ Real.exp (φ x) := by
      calc _ ≤ Real.exp c * Real.exp (φ x - c) :=
            mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (φ x - c)])
              (Real.exp_pos c).le
        _ = _ := by rw [← Real.exp_add, add_sub_cancel]
    dsimp only
    rw [← add_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right he (hρ x)
  rw [integral_const_mul, integral_add h1 (h0.const_mul _), integral_const_mul] at hl
  have := le_of_mul_le_mul_left (hl.trans h) (Real.exp_pos c)
  linarith

/-- A reading whose exponential has mean at most one for the spins alone, for every value of
the Gaussian variables, has a mean at most three times the anisotropy per variable. -/
theorem joint_entropy (hH : Continuous H) (hz : ∀ i, Continuous (z i)) (hs : 0 ≤ s)
    (hz1 : ∀ i σ, |z i σ| ≤ 1) {Φ : (K → ℝ) × (I → Spin N) → ℝ} (hΦ : Continuous Φ) {A : ℝ}
    (hA : ∀ p, |Φ p| ≤ A)
    (h : ∀ g, ∫ σ, Real.exp (Φ (g, σ)) * Real.exp (H σ) ∂prior I N ≤ partition H) :
    joint H z s Φ ≤ 3 * s * Fintype.card K := by
  have _ := sfinite_spins I N
  have _ := sfinite_noise K
  let S (p : (K → ℝ) × (I → Spin N)) : ℝ := ∑ i, p.1 i * (Real.sqrt (2 * s) * z i p.2)
  let ρ (p : (K → ℝ) × (I → Spin N)) : ℝ := Real.exp (lift H z s p.1 p.2)
  have hc (i : K) : Continuous fun σ => Real.sqrt (2 * s) * z i σ := (hz i).const_mul _
  have hS : Tame S := tame_sum _ fun i _ => (tame_noise i).mul (tame_spin (hc i))
  have hT : Tame Φ := tame_of_bounded hΦ hA
  have hw : Tame ρ := tame_weight hH hz
  have hρ (p : (K → ℝ) × (I → Spin N)) : 0 ≤ ρ p := (Real.exp_pos _).le
  have hZ : ∫ p, ρ p ∂base K I N = partition (lump H z s) := by
    have h1 := joint_const hH hz hs 1
    simp only [joint, one_mul] at h1
    exact (div_eq_one_iff_eq (partition_lump_pos hH hz).ne').mp h1
  have hle : partition H ≤ partition (lump H z s) :=
    integral_mono (hH.rexp.integrable_of_hasCompactSupport (.of_compactSpace _))
      ((continuous_lump hH hz).rexp.integrable_of_hasCompactSupport (.of_compactSpace _))
        fun σ => Real.exp_le_exp.mpr (le_add_of_nonneg_right
          (mul_nonneg hs (Finset.sum_nonneg fun i _ => sq_nonneg _)))
  -- the reading against the product law
  have he1 (p : (K → ℝ) × (I → Spin N)) :
      Real.exp (Φ p - S p) * ρ p = Real.exp (Φ p) * Real.exp (H p.2) := by
    dsimp only [ρ, S, lift]
    rw [← Real.exp_add, ← Real.exp_add]
    exact congrArg Real.exp (by ring)
  have hx : Tame fun p => Real.exp (Φ p) :=
    tame_of_bounded hΦ.rexp (A := Real.exp A) fun p => by
      rw [Real.abs_exp]
      exact Real.exp_le_exp.mpr ((le_abs_self _).trans (hA p))
  have ht1 : Tame fun p => Real.exp (Φ p) * Real.exp (H p.2) := hx.mul (tame_spin hH.rexp)
  have h1 : ∫ p, (Φ p - S p) * ρ p ∂base K I N ≤ 0 * ∫ p, ρ p ∂base K I N := by
    refine integral_mul_le_of_exp hρ hw.integrable ((hT.sub hS).mul hw).integrable ?_ ?_
    · simpa only [he1] using ht1.integrable
    · simp only [he1]
      rw [Real.exp_zero, one_mul, hZ, integral_prod _ ht1.integrable]
      refine le_trans ?_ hle
      have hi := integral_mono ht1.integrable.integral_prod_left
        (integrable_const (partition H)) h
      simpa using hi
  -- the cost of the density
  have he2 (p : (K → ℝ) × (I → Spin N)) : Real.exp (S p) * ρ p =
      Real.exp (H p.2) * Real.exp (∑ i, p.1 i * (2 * (Real.sqrt (2 * s) * z i p.2))) := by
    dsimp only [ρ, S, lift]
    rw [← Real.exp_add, ← Real.exp_add]
    refine congrArg Real.exp ?_
    rw [add_left_comm, ← Finset.sum_add_distrib]
    exact congrArg _ (Finset.sum_congr rfl fun i _ => by ring)
  have hc2 (i : K) : Continuous fun σ => 2 * (Real.sqrt (2 * s) * z i σ) := (hc i).const_mul 2
  have h2 : ∫ p, S p * ρ p ∂base K I N ≤
      (3 * s * Fintype.card K) * ∫ p, ρ p ∂base K I N := by
    refine integral_mul_le_of_exp hρ hw.integrable (hS.mul hw).integrable ?_ ?_
    · simpa only [he2] using ((tame_spin hH.rexp).mul (tame_exp hc2)).integrable
    · simp only [he2]
      rw [integral_gauss hH.rexp hc2, hZ, partition, ← integral_const_mul]
      refine integral_mono ((hH.rexp.mul (continuous_finsetSum _ fun i _ =>
        ((hc2 i).pow 2).div_const 2).rexp).integrable_of_hasCompactSupport (.of_compactSpace _))
        (((continuous_lump hH hz).rexp.const_mul _).integrable_of_hasCompactSupport
          (.of_compactSpace _)) fun σ => ?_
      dsimp only
      rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp, lump]
      have hq : ∑ i, (2 * (Real.sqrt (2 * s) * z i σ)) ^ 2 / 2 = 4 * (s * ∑ i, z i σ ^ 2) := by
        rw [← gauss_square hs, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
      have hn : ∑ i, z i σ ^ 2 ≤ Fintype.card K := by
        refine (Finset.sum_le_sum fun i _ => (sq_le_one_iff_abs_le_one _).mpr (hz1 i σ)).trans ?_
        simp
      rw [hq]
      nlinarith [mul_le_mul_of_nonneg_left hn hs]
  have h3 : ∫ p, Φ p * ρ p ∂base K I N = (∫ p, (Φ p - S p) * ρ p ∂base K I N) +
      ∫ p, S p * ρ p ∂base K I N := by
    rw [← integral_add ((hT.sub hS).mul hw).integrable (hS.mul hw).integrable]
    exact integral_congr_ae (.of_forall fun p => by ring)
  rw [joint, div_le_iff₀ (partition_lump_pos hH hz)]
  change ∫ p, Φ p * ρ p ∂base K I N ≤ _
  rw [hZ] at h1 h2
  linarith

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Anisotropy
end
