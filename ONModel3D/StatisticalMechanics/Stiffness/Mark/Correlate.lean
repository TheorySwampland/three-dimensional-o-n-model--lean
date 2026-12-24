module

public import ONModel3D.StatisticalMechanics.Stiffness.Mark.Transport
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-! Two estimates in the angle at one site,
continuity/scalar-variance/transport.md, section 4. The partition function of
the other axis changes only by a factor which depends on the total coupling and
the field at the site. A decreasing function and the cosine are positively
correlated under the uniform angle. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Mark

open Function MeasureTheory Set
open FixedCenter.Large.Wick (signed energy hasDerivAt_energy hasDerivAt_update_apply signed_update)

variable {V : Type*} [Fintype V] [DecidableEq V] {J : V → V → ℝ} {ℓ r d : V → ℝ}

/-- The total coupling and the field at one site. -/
def strain (J : V → V → ℝ) (r : V → ℝ) (i : V) : ℝ := ∑ j, |J i j| + |r i|

/-- The partition function changes by a bounded factor in one amplitude. -/
theorem mass_le_exp (hJ : ∀ x y, J x y = J y x) {b : V → ℝ} (hb : ∀ j, |b j| ≤ 1) (i : V)
    {x y : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) :
    mass J r (update b i x) ≤ Real.exp (strain J r i) * mass J r (update b i y) := by
  have key (s : V → ℤˣ) : energy J (signed s (update b i x)) + ∑ j, r j * signed s (update b i x) j ≤
      strain J r i + (energy J (signed s (update b i y)) + ∑ j, r j * signed s (update b i y) j) := by
    let ε : ℝ := ((s i : ℤ) : ℝ)
    let ξ := signed s b
    let G (t : ℝ) : ℝ := energy J (update ξ i (ε * t)) + ∑ j, r j * update ξ i (ε * t) j
    let G' (t : ℝ) : ℝ := (∑ k, J i k * update ξ i (ε * t) k) * ε + r i * ε
    have hε : |ε| = 1 := by
      rcases Int.units_eq_one_or (s i) with h | h <;> simp [ε, h]
    have hG (t : ℝ) : HasDerivAt G (G' t) t := by
      have h1 : HasDerivAt (fun t : ℝ => ε * t) ε t := by
        simpa using (hasDerivAt_id' t).const_mul ε
      have h2 := (hasDerivAt_energy hJ ξ i (ε * t)).comp t h1
      have h3 : HasDerivAt (fun t => ∑ j, r j * update ξ i t j) (r i) (ε * t) := by
        have h : HasDerivAt (fun t => ∑ j, r j * update ξ i t j)
            (∑ j, r j * (if j = i then 1 else 0)) (ε * t) :=
          HasDerivAt.fun_sum fun j _ => (hasDerivAt_update_apply ξ i j _).const_mul _
        simpa using h
      exact h2.add (h3.comp t h1)
    have hb' (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) (k : V) : |update ξ i (ε * t) k| ≤ 1 := by
      by_cases hk : k = i
      · subst hk
        rw [update_self, abs_mul, hε, one_mul, abs_of_nonneg ht.1]
        exact ht.2
      · rw [update_of_ne hk]
        change |((s k : ℤ) : ℝ) * b k| ≤ 1
        have : |((s k : ℤ) : ℝ)| = 1 := by
          rcases Int.units_eq_one_or (s k) with h | h <;> simp [h]
        rw [abs_mul, this, one_mul]
        exact hb k
    have hB (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : ‖G' t‖ ≤ strain J r i := by
      have h1 : |∑ k, J i k * update ξ i (ε * t) k| ≤ ∑ k, |J i k| :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => by
          rw [abs_mul]
          exact mul_le_of_le_one_right (abs_nonneg _) (hb' t ht k))
      calc ‖G' t‖ ≤ |(∑ k, J i k * update ξ i (ε * t) k) * ε| + |r i * ε| := abs_add_le _ _
        _ = |∑ k, J i k * update ξ i (ε * t) k| + |r i| := by
          rw [abs_mul, abs_mul, hε, mul_one, mul_one]
        _ ≤ _ := add_le_add h1 le_rfl
    have h4 := (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t _ => (hG t).hasDerivWithinAt) hB hy hx
    have hs : 0 ≤ strain J r i := by unfold strain; positivity
    have h5 : ‖x - y‖ ≤ 1 := by
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
    have h6 := (le_abs_self _).trans (h4.trans (mul_le_of_le_one_right hs h5))
    have hu (t : ℝ) : signed s (update b i t) = update ξ i (ε * t) := signed_update s b i t
    simp only [hu]
    change G x ≤ strain J r i + G y
    linarith only [h6]
  simp only [mass, signSum, one_mul]
  rw [← mul_div_assoc, Finset.mul_sum]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun s _ => ?_) (by positivity)
  rw [← Real.exp_add]
  exact Real.exp_le_exp.mpr (key s)

/-- A decreasing function and the cosine are positively correlated. -/
theorem integral_antitone_le {g : ℝ → ℝ} (hg : Continuous g)
    (ha : AntitoneOn g (Icc 0 (Real.pi / 2))) :
    ∫ s, g s ∂quarter ≤ Real.pi / 2 * ∫ s, Real.cos s * g s ∂quarter := by
  have hi {f : ℝ → ℝ} (hf : Continuous f) : Integrable f quarter := by
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hf.continuousOn (s := Icc 0 (Real.pi / 2)))
    refine Integrable.of_bound hf.aestronglyMeasurable C ?_
    filter_upwards [ae_quarter] with t ht using hC t ht
  have hπ := Real.pi_pos
  let c := 2 / Real.pi
  have hc1 : c ≤ 1 := (div_le_one hπ).mpr Real.two_le_pi
  have hc0 : 0 ≤ c := by positivity
  let z := Real.arccos c
  have hz : z ∈ Icc 0 (Real.pi / 2) := ⟨Real.arccos_nonneg _, Real.arccos_le_pi_div_two.mpr hc0⟩
  have hcz : Real.cos z = c := Real.cos_arccos (by linarith) hc1
  have hcos : ∫ s, Real.cos s ∂quarter = c := by
    rw [integral_quarter, integral_cos, Real.sin_pi_div_two, Real.sin_zero, sub_zero, mul_one]
  have h1 : 0 ≤ ∫ s, (g s - g z) * (Real.cos s - c) ∂quarter := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [ae_quarter] with s hs
    have hs' : s ∈ Icc 0 Real.pi := ⟨hs.1, by linarith [hs.2]⟩
    have hz' : z ∈ Icc 0 Real.pi := ⟨hz.1, by linarith [hz.2]⟩
    rcases le_total s z with h | h
    · refine mul_nonneg (sub_nonneg.mpr (ha hs hz h)) (sub_nonneg.mpr ?_)
      rw [← hcz]
      exact Real.strictAntiOn_cos.antitoneOn hs' hz' h
    · refine mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (ha hz hs h)) (sub_nonpos.mpr ?_)
      rw [← hcz]
      exact Real.strictAntiOn_cos.antitoneOn hz' hs' h
  have e : (fun s => (g s - g z) * (Real.cos s - c)) = fun s =>
      (Real.cos s * g s - c * g s) - (g z * Real.cos s - g z * c) := funext fun s => by ring
  have i1 : Integrable (fun s => Real.cos s * g s) quarter := hi (Real.continuous_cos.mul hg)
  have i2 : Integrable (fun s => c * g s) quarter := (hi hg).const_mul c
  have i3 : Integrable (fun s => g z * Real.cos s) quarter :=
    (hi Real.continuous_cos).const_mul (g z)
  have i4 : Integrable (fun _ : ℝ => g z * c) quarter := integrable_const _
  have e2 : ∫ s, (g s - g z) * (Real.cos s - c) ∂quarter =
      ∫ s, Real.cos s * g s ∂quarter - c * ∫ s, g s ∂quarter := by
    rw [e]
    refine (integral_sub (i1.sub i2) (i3.sub i4)).trans ?_
    have q1 := integral_sub i1 i2
    have q2 := integral_sub i3 i4
    simp only [Pi.sub_apply] at q1 q2 ⊢
    rw [q1, q2, integral_const_mul, integral_const_mul, hcos, integral_const, probReal_univ, one_smul]
    ring
  rw [e2, sub_nonneg] at h1
  have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ Real.pi / 2)
  have h3 : Real.pi / 2 * (c * ∫ s, g s ∂quarter) = ∫ s, g s ∂quarter := by
    simp only [c]
    field_simp
  rwa [h3] at h2

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Mark
end
