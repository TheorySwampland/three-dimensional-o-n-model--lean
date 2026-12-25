module

public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Anisotropy.Noise
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Tactic.Linarith

/-! Linearize a sum of squares by Gaussian variables. The spins keep their
law, and the conditional law given the variables has linear fields,
critical-state/work/moderate.md, section three, item 7. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Anisotropy

open MeasureTheory ProbabilityTheory LeeYang
open LayerBridge.Capacity (abs_mean_le mean_mono)

variable {N : ℕ+} {I K : Type} [Fintype K]
  (H : (I → Spin N) → ℝ) (z : K → (I → Spin N) → ℝ) (s : ℝ)

/-- The action given the Gaussian variables. -/
def lift (g : K → ℝ) (σ : I → Spin N) : ℝ := H σ + ∑ i, g i * (Real.sqrt (2 * s) * z i σ)

/-- The action after the Gaussian variables have been integrated. -/
def lump (σ : I → Spin N) : ℝ := H σ + s * ∑ i, z i σ ^ 2

variable [Fintype I]

/-- The mean of a reading of the spins and the Gaussian variables. -/
def joint (F : (K → ℝ) × (I → Spin N) → ℝ) : ℝ :=
  (∫ p, F p * Real.exp (lift H z s p.1 p.2) ∂base K I N) / partition (lump H z s)


variable {H z s} {F G : (K → ℝ) × (I → Spin N) → ℝ} (hH : Continuous H)
  (hz : ∀ i, Continuous (z i))

include hH hz

omit [Fintype I] in
theorem continuous_lift (g : K → ℝ) : Continuous (lift H z s g) :=
  hH.add (continuous_finsetSum _ fun i _ => ((hz i).const_mul _).const_mul _)

omit [Fintype I] in
theorem continuous_lump : Continuous (lump H z s) :=
  hH.add ((continuous_finsetSum _ fun i _ => (hz i).pow 2).const_mul s)

omit [Fintype I] in
theorem tame_weight : Tame fun p => Real.exp (lift H z s p.1 p.2) := by
  have h := (tame_spin (K := K) hH.rexp).mul (tame_exp fun i => (hz i).const_mul (Real.sqrt (2*s)))
  simp only [← Real.exp_add] at h
  exact h

theorem partition_lump_pos : 0 < partition (lump H z s) :=
  LeeYang.partition_pos (continuous_lump hH hz)

theorem joint_add (hF : Tame F) (hG : Tame G) :
    joint H z s (fun p => F p + G p) = joint H z s F + joint H z s G := by
  have hw := tame_weight (s := s) hH hz
  simp only [joint, add_mul]
  rw [integral_add (hF.mul hw).integrable (hG.mul hw).integrable, add_div]

omit hH hz in
theorem joint_const_mul (t : ℝ) (F : (K → ℝ) × (I → Spin N) → ℝ) :
    joint H z s (fun p => t * F p) = t * joint H z s F := by
  simp only [joint, mul_assoc, integral_const_mul, mul_div_assoc]

theorem joint_sum {J : Type} (S : Finset J) {F : J → (K → ℝ) × (I → Spin N) → ℝ}
    (h : ∀ j, Tame (F j)) :
    joint H z s (fun p => ∑ j ∈ S, F j p) = ∑ j ∈ S, joint H z s (F j) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [joint]
  | @insert j S hj ih =>
    simp only [Finset.sum_insert hj]
    rw [joint_add hH hz (h j) (tame_sum S fun i _ => h i), ih]

theorem joint_mono (hF : Tame F) (hG : Tame G) (h : ∀ p, F p ≤ G p) :
    joint H z s F ≤ joint H z s G := by
  have hw := tame_weight (s := s) hH hz
  exact div_le_div_of_nonneg_right (integral_mono (hF.mul hw).integrable (hG.mul hw).integrable
    fun p => mul_le_mul_of_nonneg_right (h p) (Real.exp_pos _).le)
      (partition_lump_pos hH hz).le

omit [Fintype I] hH hz in
theorem gauss_square (hs : 0 ≤ s) (σ : I → Spin N) :
    ∑ i, (Real.sqrt (2 * s) * z i σ) ^ 2 / 2 = s * ∑ i, z i σ ^ 2 := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  ring

/-- The spins keep the law with the sum of squares. -/
theorem joint_spin (hs : 0 ≤ s) {f : (I → Spin N) → ℝ} (hf : Continuous f) :
    joint H z s (fun p => f p.2) = mean (lump H z s) f := by
  have h := integral_gauss (K := K) (hf.mul hH.rexp)
    fun i => (hz i).const_mul (Real.sqrt (2 * s))
  rw [joint, mean]
  refine congrArg (· / _) (Eq.trans (integral_congr_ae (.of_forall fun p => ?_))
    (h.trans (integral_congr_ae (.of_forall fun σ => ?_))))
  · simp only [lift, Real.exp_add, Pi.mul_apply, mul_assoc]
  · simp only [lump, Real.exp_add, Pi.mul_apply, mul_assoc, gauss_square hs]

theorem joint_const (hs : 0 ≤ s) (t : ℝ) : joint H z s (fun _ => t) = t := by
  rw [joint_spin hH hz hs (f := fun _ => t) continuous_const,
    LayerBridge.Capacity.mean_const (continuous_lump hH hz)]

theorem tame_mean (h : Tame F) :
    Tame fun p : (K → ℝ) × (I → Spin N) => mean (lift H z s p.1) fun σ => F (p.1, σ) := by
  obtain ⟨hF, A, r, hA, hr, hb⟩ := h
  have hc (G : (K → ℝ) × (I → Spin N) → ℝ) (hG : Continuous G) :
      Continuous fun g : K → ℝ => ∫ σ, G (g, σ) * Real.exp (lift H z s g σ) ∂prior I N := by
    have h := continuous_parametric_integral_of_continuous (μ := prior I N)
      (f := fun (g : K → ℝ) (σ : I → Spin N) => G (g, σ) * Real.exp (lift H z s g σ))
      (hG.mul (tame_weight hH hz).1) isCompact_univ
    simpa only [Measure.restrict_univ] using h
  have hp : Continuous fun g : K → ℝ => partition (lift H z s g) := by
    have h := hc (fun _ => 1) continuous_const
    simp only [one_mul] at h
    exact h
  have hm : Continuous fun g : K → ℝ => mean (lift H z s g) fun σ => F (g, σ) :=
    (hc F hF).div hp fun g => (LeeYang.partition_pos (continuous_lift hH hz g)).ne'
  exact ⟨hm.comp continuous_fst, A, r, hA, hr, fun p => abs_mean_le (continuous_lift hH hz _)
    (hF.comp (continuous_const.prodMk continuous_id)) fun σ => hb (p.1, σ)⟩

/-- The mean over the spins may be taken first. -/
theorem joint_tower (h : Tame F) :
    joint H z s (fun p => mean (lift H z s p.1) fun σ => F (p.1, σ)) = joint H z s F := by
  have _ := sfinite_spins I N
  have _ := sfinite_noise K
  have hw := tame_weight (s := s) hH hz
  have hm := tame_mean (s := s) hH hz h
  refine congrArg (· / _) ?_
  rw [integral_prod _ (hm.mul hw).integrable, integral_prod _ (h.mul hw).integrable]
  refine integral_congr_ae (.of_forall fun g => ?_)
  dsimp only
  rw [integral_const_mul]
  exact div_mul_cancel₀ _ (LeeYang.partition_pos (continuous_lift hH hz g)).ne'

theorem joint_tower_spin (hs : 0 ≤ s) {f : (I → Spin N) → ℝ} (hf : Continuous f) :
    joint H z s (fun p => mean (lift H z s p.1) f) = mean (lump H z s) f :=
  (joint_tower hH hz (F := fun p => f p.2) (tame_spin hf)).trans (joint_spin hH hz hs hf)

/-- A Gaussian variable has a bounded second moment under the tilted law. -/
theorem joint_noise_sq (hs : 0 ≤ s) (hs1 : s ≤ 1) (hz1 : ∀ i σ, |z i σ| ≤ 1) (i : K) :
    joint H z s (fun p => p.1 i ^ 2) ≤ 4 * Real.exp 2 := by
  classical
  have he (t : ℝ) (ht : |t| = 1) :
      joint H z s (fun p => Real.exp (t * p.1 i)) ≤ Real.exp 2 := by
    let c (j : K) (σ : I → Spin N) := Real.sqrt (2 * s) * z j σ + if j = i then t else 0
    have hc (j : K) : Continuous (c j) := ((hz j).const_mul _).add continuous_const
    have h := integral_gauss (K := K) hH.rexp hc
    have h1 : ∫ p, Real.exp (t * p.1 i) * Real.exp (lift H z s p.1 p.2) ∂base K I N =
        ∫ σ, Real.exp (H σ) * Real.exp (∑ j, c j σ ^ 2 / 2) ∂prior I N := by
      refine Eq.trans (integral_congr_ae (.of_forall fun p => ?_)) h
      dsimp only [c, lift]
      rw [← Real.exp_add, ← Real.exp_add]
      refine congrArg Real.exp ?_
      simp only [mul_add, mul_ite, mul_zero, Finset.sum_add_distrib, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true]
      ring
    have h2 (σ : I → Spin N) : ∑ j, c j σ ^ 2 / 2 ≤ s * ∑ j, z j σ ^ 2 + 2 := by
      have hq : ∑ j, c j σ ^ 2 / 2 =
          s * ∑ j, z j σ ^ 2 + Real.sqrt (2 * s) * z i σ * t + 1 / 2 := by
        have ht2 : t ^ 2 = 1 := by rw [← sq_abs, ht, one_pow]
        have hj (j : K) : c j σ ^ 2 / 2 = (Real.sqrt (2 * s) * z j σ) ^ 2 / 2 +
            ((if j = i then Real.sqrt (2 * s) * z i σ * t else 0) +
              if j = i then 1 / 2 else 0) := by
          dsimp only [c]
          split_ifs with hj
          · subst hj
            linear_combination (1/2) * ht2
          · ring
        simp only [hj, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
          gauss_square hs]
        ring
      have hr : Real.sqrt (2 * s) * z i σ * t ≤ 3 / 2 := by
        refine (le_abs_self _).trans ?_
        rw [abs_mul, abs_mul, ht, mul_one, abs_of_nonneg (Real.sqrt_nonneg _)]
        have h3 : Real.sqrt (2 * s) ≤ 3 / 2 :=
          Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
        exact (mul_le_mul h3 (hz1 i σ) (abs_nonneg _) (by norm_num)).trans (by norm_num)
      linarith
    rw [joint, h1, div_le_iff₀ (partition_lump_pos hH hz), partition, ← integral_const_mul]
    refine integral_mono ?_ ?_ fun σ => ?_
    · exact (hH.rexp.mul (continuous_finsetSum _ fun j _ =>
        ((hc j).pow 2).div_const 2).rexp).integrable_of_hasCompactSupport (.of_compactSpace _)
    · exact ((continuous_lump hH hz).rexp.const_mul _).integrable_of_hasCompactSupport
        (.of_compactSpace _)
    · dsimp only
      rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp, lump]
      linarith [h2 σ]
  have ht (t : ℝ) : Tame fun p : (K → ℝ) × (I → Spin N) => Real.exp (t * p.1 i) := by
    have h := tame_exp (N := N) (I := I) (K := K) (c := fun j _ => if j = i then t else 0)
      fun j => continuous_const
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h
    simpa only [mul_comm t] using h
  have hm := joint_mono (s := s) hH hz ((tame_noise (I := I) (N := N) i).mul (tame_noise i))
    (((ht 1).add (ht (-1))).const_mul 2) fun p => by
      have hq := Real.quadratic_le_exp_of_nonneg (abs_nonneg (p.1 i))
      have h2 : |p.1 i| ^ 2 = p.1 i * p.1 i := by rw [sq_abs, sq]
      have h3 : Real.exp |p.1 i| ≤ Real.exp (1 * p.1 i) + Real.exp (-1 * p.1 i) := by
        rcases abs_cases (p.1 i) with h | h <;> rw [h.1]
        · rw [one_mul]
          linarith [Real.exp_pos (-1 * p.1 i)]
        · rw [neg_one_mul]
          linarith [Real.exp_pos (1 * p.1 i)]
      nlinarith [abs_nonneg (p.1 i)]
  simp only [← sq] at hm
  rw [joint_const_mul, joint_add hH hz (ht 1) (ht (-1))] at hm
  linarith [he 1 (by simp), he (-1) (by simp)]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Anisotropy
end
