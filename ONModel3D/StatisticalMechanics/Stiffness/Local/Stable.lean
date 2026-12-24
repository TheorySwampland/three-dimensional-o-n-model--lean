module

public import ONModel3D.StatisticalMechanics.Stiffness.Local.Torque
public import ONModel3D.StatisticalMechanics.Stiffness.Local.Gap.Poincare
import Mathlib.Tactic.Linarith

/-! The angle weight of a finite ferromagnet in positive fields satisfies the
hypotheses of the Poincaré inequality on the cube, with the reciprocal of the
smaller field at each site as its constant. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Local

open ConstructiveQFT.Model.Ising3D.ScalingLimit.DSS
open Gap (HasPartial)
open scoped Classical

variable {V : Type} [Fintype V] {J : V → V → ℝ} {ℓ r : V → ℝ}

/-- The partial derivative of the torque. -/
def torqueSlope (J : V → V → ℝ) (ℓ r : V → ℝ) (i : V) (t : V → ℝ) : ℝ :=
  ∑ j, (ℓ j * (cosines t i * ((if j = i then 1 else 0) * secondMean J r t j +
      sines t j * cov (scaled J (sines t)) (scaledField r (sines t)) (fun σ => sgn (σ j))
        (pull J r (sines t) i))) -
    r j * (-sines t i * ((if j = i then 1 else 0) * firstMean J ℓ t j +
      cosines t j * cov (scaled J (cosines t)) (scaledField ℓ (cosines t)) (fun σ => sgn (σ j))
        (pull J ℓ (cosines t) i))))

theorem hasPartial_torque (J : V → V → ℝ) (ℓ r : V → ℝ) (i : V) :
    HasPartial (torque J ℓ r) (torqueSlope J ℓ r i) i := by
  have h1 (ℓ : V → ℝ) (j : V) := partial_mul (partial_length i j)
    (g := fun a => mean (scaled J a) (scaledField ℓ a) j)
    (g' := fun a => cov (scaled J a) (scaledField ℓ a) (fun σ => sgn (σ j)) (pull J ℓ a i))
    (fun a => hasDerivAt_average J ℓ a i fun σ => sgn (σ j))
  have h2 := partial_sum (i := i) fun j => partial_sub
    (partial_const_mul (ℓ j) (partial_sines (h1 r j)))
    (partial_const_mul (r j) (partial_cosines (h1 ℓ j)))
  have e : torque J ℓ r = fun t => ∑ j, (ℓ j * (sines t j * secondMean J r t j) -
      r j * (cosines t j * firstMean J ℓ t j)) := by
    funext t
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [e]
  exact h2

theorem continuous_firstMean (J : V → V → ℝ) (ℓ : V → ℝ) (i : V) :
    Continuous fun t => firstMean J ℓ t i :=
  (continuous_average_scaled J ℓ (f := fun _ σ => sgn (σ i)) fun _ => continuous_const).comp
    continuous_cosines

theorem continuous_secondMean (J : V → V → ℝ) (r : V → ℝ) (i : V) :
    Continuous fun t => secondMean J r t i :=
  (continuous_average_scaled J r (f := fun _ σ => sgn (σ i)) fun _ => continuous_const).comp
    continuous_sines

theorem continuous_angleWeight (J : V → V → ℝ) (ℓ r : V → ℝ) :
    Continuous (angleWeight J ℓ r) :=
  ((continuous_part_scaled J ℓ).comp continuous_cosines).mul
    ((continuous_part_scaled J r).comp continuous_sines)

theorem continuous_torque (J : V → V → ℝ) (ℓ r : V → ℝ) : Continuous (torque J ℓ r) :=
  continuous_finsetSum _ fun j _ =>
    ((continuous_const.mul ((continuous_apply j).comp continuous_sines)).mul
      (continuous_secondMean J r j)).sub
    ((continuous_const.mul ((continuous_apply j).comp continuous_cosines)).mul
      (continuous_firstMean J ℓ j))

theorem continuous_torqueSlope (J : V → V → ℝ) (ℓ r : V → ℝ) (i : V) :
    Continuous (torqueSlope J ℓ r i) := by
  have hc (j : V) := (continuous_apply j).comp (continuous_cosines (V := V))
  have hs (j : V) := (continuous_apply j).comp (continuous_sines (V := V))
  have h1 (ℓ : V → ℝ) (j : V) : Continuous fun a => cov (scaled J a) (scaledField ℓ a)
      (fun σ => sgn (σ j)) (pull J ℓ a i) :=
    continuous_cov_scaled J ℓ (fun _ => continuous_const) (continuous_pull J ℓ i)
  exact continuous_finsetSum _ fun j _ =>
    (continuous_const.mul ((hc i).mul ((continuous_const.mul (continuous_secondMean J r j)).add
      ((hs j).mul ((h1 r j).comp continuous_sines))))).sub
    (continuous_const.mul ((hs i).neg.mul ((continuous_const.mul (continuous_firstMean J ℓ j)).add
      ((hc j).mul ((h1 ℓ j).comp continuous_cosines)))))

theorem firstMean_nonneg (hJ : ∀ i j, 0 ≤ J i j) (hℓ : ∀ i, 0 ≤ ℓ i) {t : V → ℝ}
    (ht : t ∈ quadrants V) (i : V) : 0 ≤ firstMean J ℓ t i :=
  mean_nonneg _ (scaled_nonneg hJ (cosines_nonneg ht)) _
    (scaledField_nonneg hℓ (cosines_nonneg ht)) i

theorem secondMean_nonneg (hJ : ∀ i j, 0 ≤ J i j) (hr : ∀ i, 0 ≤ r i) {t : V → ℝ}
    (ht : t ∈ quadrants V) (i : V) : 0 ≤ secondMean J r t i :=
  mean_nonneg _ (scaled_nonneg hJ (sines_nonneg ht)) _
    (scaledField_nonneg hr (sines_nonneg ht)) i

/-- The torque grows at least like the smaller field times the flux field. -/
theorem le_torqueSlope (hJ : ∀ i j, 0 ≤ J i j) (hℓ : ∀ i, 0 ≤ ℓ i) (hr : ∀ i, 0 ≤ r i)
    {t : V → ℝ} (ht : t ∈ quadrants V) (i : V) :
    min (ℓ i) (r i) * (firstMean J ℓ t i * secondMean J r t i) ≤ torqueSlope J ℓ r i t := by
  have hM := firstMean_nonneg hJ hℓ ht i
  have hN := secondMean_nonneg hJ hr ht i
  have hM1 : firstMean J ℓ t i < 1 := mean_lt_one _ _ i
  have hN1 : secondMean J r t i < 1 := mean_lt_one _ _ i
  have hc := cosines_nonneg ht i
  have hs := sines_nonneg ht i
  have h1 : ℓ i * (cosines t i * secondMean J r t i) + r i * (sines t i * firstMean J ℓ t i) ≤
      torqueSlope J ℓ r i t := by
    have h2 (j : V) : (if j = i then ℓ i * (cosines t i * secondMean J r t i) +
        r i * (sines t i * firstMean J ℓ t i) else 0) ≤
        ℓ j * (cosines t i * ((if j = i then 1 else 0) * secondMean J r t j +
          sines t j * cov (scaled J (sines t)) (scaledField r (sines t)) (fun σ => sgn (σ j))
            (pull J r (sines t) i))) -
        r j * (-sines t i * ((if j = i then 1 else 0) * firstMean J ℓ t j +
          cosines t j * cov (scaled J (cosines t)) (scaledField ℓ (cosines t))
            (fun σ => sgn (σ j)) (pull J ℓ (cosines t) i))) := by
      have a1 := mul_nonneg (mul_nonneg (hℓ j) hc) (mul_nonneg (sines_nonneg ht j)
        (cov_pull_nonneg hJ hr (sines_nonneg ht) i j))
      have a2 := mul_nonneg (mul_nonneg (hr j) hs) (mul_nonneg (cosines_nonneg ht j)
        (cov_pull_nonneg hJ hℓ (cosines_nonneg ht) i j))
      by_cases hj : j = i
      · subst hj
        simp only [ite_true, one_mul]
        linarith
      · simp only [hj, ite_false, zero_mul, zero_add]
        linarith
    refine le_trans ?_ (Finset.sum_le_sum fun j _ => h2 j)
    simp
  refine le_trans ?_ h1
  have hd0 : 0 ≤ min (ℓ i) (r i) := le_min (hℓ i) (hr i)
  have hab : 1 ≤ cosines t i + sines t i := by
    have h3 := Real.sin_sq_add_cos_sq (t i)
    simp only [cosines, sines] at hc hs ⊢
    nlinarith
  have h4 : firstMean J ℓ t i * secondMean J r t i ≤
      cosines t i * secondMean J r t i + sines t i * firstMean J ℓ t i := by
    nlinarith [mul_nonneg hM hN, mul_nonneg hc (mul_nonneg hN (sub_nonneg.mpr hM1.le)),
      mul_nonneg hs (mul_nonneg hM (sub_nonneg.mpr hN1.le))]
  have h5 := mul_le_mul_of_nonneg_left h4 hd0
  have h6 := mul_le_mul_of_nonneg_right (min_le_left (ℓ i) (r i)) (mul_nonneg hc hN)
  have h7 := mul_le_mul_of_nonneg_right (min_le_right (ℓ i) (r i)) (mul_nonneg hs hM)
  linarith

/-- A mean is positive where the length and the field are. -/
theorem mean_scaled_pos (hJ : ∀ i j, 0 ≤ J i j) (hℓ : ∀ i, 0 ≤ ℓ i) {a : V → ℝ}
    (ha : ∀ i, 0 ≤ a i) {i : V} (hi : 0 < ℓ i * a i) :
    0 < mean (scaled J a) (scaledField ℓ a) i := by
  have h1 := mean_mono_all (J := fun _ _ => 0) (h := fieldAt i (ℓ i * a i))
    (K := scaled J a) (k := scaledField ℓ a) (fun _ _ => le_rfl)
    (fun j => by unfold fieldAt; split_ifs; exacts [hi.le, le_rfl])
    (scaled_nonneg hJ ha) (fun j => by
      unfold fieldAt
      split_ifs with h
      · exact h ▸ le_rfl
      · exact scaledField_nonneg hℓ ha j) i
  refine lt_of_lt_of_le ?_ h1
  have h2 := mean_field_update (fun _ _ : V => (0 : ℝ)) 0 i (ℓ i * a i)
  rw [zero_add, mean_zero] at h2
  rw [h2]
  simp only [zero_mul, zero_add, add_zero, div_one]
  rw [Real.tanh_eq_sinh_div_cosh]
  exact div_pos (Real.sinh_pos_iff.mpr hi) (Real.cosh_pos _)

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Local
end
