module

public import ONModel3D.StatisticalMechanics.Stiffness.Cut.Site
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The weighted square norm of the quadrant derivative of one prediction at one
site is at most the sum of the increments of the prediction in the dyadic cubes
around the site, each with a negative power of the radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Cut

open MeasureTheory
open Mark (Axes)
open Color (shade Disintegrates swirlAt)

variable {N : ℕ+} {β C CD : ℝ} {E : Axes N} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {F : SpinConfiguration N → ℝ} {S : Finset Site} {x : Site} {q r J : ℕ}
  {K : Site → SpinConfiguration N → ℝ} {D : Site → SpinConfiguration N → ℝ} {η : SpinConfiguration N}
  {g : Site → SpinConfiguration N → Signs → ℝ} {b : ℝ}

/-- Functions on the frontier bounded by the increments of the prediction from `S`. -/
structure IsLoose (ν : ProbabilityMeasure (SpinConfiguration N)) (CD : ℝ) (S : Finset Site)
    (F : SpinConfiguration N → ℝ) (D : Site → SpinConfiguration N → ℝ) : Prop where
  continuous : ∀ x, Continuous (D x)
  zero : ∀ x ∉ frontier S, ∀ σ, D x σ = 0
  bound : ∀ x, ∫ σ, D x σ ^ 2 ∂ν.toMeasure ≤ CD * (gain ν F ↑(S ∪ cell x 1) - gain ν F S)

/-- The derivatives of the prediction from `S` under rotations of one spin. -/
structure IsTurn (β : ℝ) (E : Axes N) (ν : ProbabilityMeasure (SpinConfiguration N)) (CD : ℝ)
    (S : Finset Site) (F : SpinConfiguration N → ℝ) (D : Site → SpinConfiguration N → ℝ) : Prop
    extends IsLoose ν CD S F D where
  deriv : ∀ x σ, HasDerivAt (fun θ => predict β ν S F (swirlAt E x θ σ)) (D x σ) 0

theorem isLoose_zero (hCD : 0 ≤ CD) (hF : Continuous F) (S : Finset Site) : IsLoose ν CD S F 0 where
  continuous _ := continuous_const
  zero _ _ _ := rfl
  bound x := by
    have h := gain_mono (ν := ν) hF (Finset.coe_subset.mpr (Finset.subset_union_left (s₁ := S)
      (s₂ := cell x 1)))
    simpa using mul_nonneg hCD (sub_nonneg.mpr h)

/-- The prediction after the cube of radius `2 ^ j` is removed. -/
def shrink (β : ℝ) (ν : ProbabilityMeasure (SpinConfiguration N)) (S : Finset Site)
    (F : SpinConfiguration N → ℝ) (x : Site) (j : ℕ) : SpinConfiguration N → ℝ :=
  predict β ν (S \ cell x (2 ^ j)) F

theorem shrink_subset (S : Finset Site) (x : Site) (j : ℕ) :
    S \ cell x (2 ^ (j+1)) ⊆ S \ cell x (2 ^ j) :=
  Finset.sdiff_subset_sdiff subset_rfl (cell_mono x (Nat.pow_le_pow_right two_pos (Nat.le_succ j)))

theorem continuous_shrink (hF : Continuous F) (hd : DependsOn F ((S : Set Site)ᶜ)) (x : Site) (j : ℕ) :
    Continuous (shrink β ν S F x j) :=
  continuous_predict hF (exterior_mono Finset.sdiff_subset hd)

theorem dependsOn_shrink {T : Finset Site} (h : S \ cell x (2 ^ r) ⊆ T) :
    DependsOn (shrink β ν S F x r) (T : Set Site) :=
  (dependsOn_predict β ν _ F).mono (Finset.coe_subset.mpr ((frontier_subset _).trans h))

/-- The pointwise bound at one environment. -/
theorem IsSignBound.respond_le (h : IsSignBound β E q C K η) (hg : IsReading g b) (hC : 0 ≤ C)
    (hK : ∀ x η, 1 ≤ K x η) (hF : Continuous F) (hd : DependsOn F ((S : Set Site)ᶜ))
    (hD : ∀ x, Continuous (D x)) (J : ℕ) :
    |respond β E g (predict β ν S F) D x η / K x η| ≤
      root β E (D x) η + 2 * b * root β E (fun σ => predict β ν S F σ - shrink β ν S F x 0 σ) η +
        (∑ j ∈ Finset.range J, b * C * ((2:ℝ) ^ j) ^ (-(q:ℝ)) *
            root β E (fun σ => shrink β ν S F x j σ - shrink β ν S F x (j+1) σ) η +
          b * C * ((2:ℝ) ^ J) ^ (-(q:ℝ)) * root β E (shrink β ν S F x J) η) := by
  have hc : 0 ≤ b := hg.pos.le
  have hK0 : 0 < K x η := one_pos.trans_le (hK x η)
  have cP := continuous_predict (β := β) (ν := ν) hF hd
  have cS (j : ℕ) := continuous_shrink (β := β) (ν := ν) hF hd x j
  have cg := hg.continuous_right x η
  have hpow (j : ℕ) : (((2 ^ j : ℕ) : ℝ) + 1) ^ (-(q:ℝ)) ≤ ((2:ℝ) ^ j) ^ (-(q:ℝ)) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) (by push_cast; linarith only)
      (neg_nonpos.mpr (Nat.cast_nonneg q))
  -- a function which reads only the signs outside the cube of radius `2 ^ j`
  have hfar (j : ℕ) {u : SpinConfiguration N → ℝ}
      (hu : DependsOn u ((S \ cell x (2 ^ j) : Finset Site) : Set Site)) :
      |signCov β E η (lift E u η) (g x η)| ≤
        b * C * ((2:ℝ) ^ j) ^ (-(q:ℝ)) * root β E u η * K x η := by
    refine (h.far_le hg hu Finset.sdiff_disjoint).trans ?_
    have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hpow j) (mul_nonneg hc hC))
      (mul_nonneg (root_nonneg (β := β) (E := E) u η) hK0.le)
    linarith only [h1]
  have h0 : |signCov β E η (lift E (predict β ν S F) η) (g x η)| ≤
      |signCov β E η (lift E (fun σ => predict β ν S F σ - shrink β ν S F x 0 σ) η)
        (g x η)| + |signCov β E η (lift E (shrink β ν S F x 0) η) (g x η)| := by
    rw [signCov_sub cP (cS 0) cg]
    linarith only [abs_sub_abs_le_abs_sub (signCov β E η (lift E (predict β ν S F) η) (g x η))
      (signCov β E η (lift E (shrink β ν S F x 0) η) (g x η))]
  have h1 := abs_signCov_lift_le (β := β) (E := E)
    (f := fun σ => predict β ν S F σ - shrink β ν S F x 0 σ) (cP.sub (cS 0)) hc (hg.bound x η) η
  have h2 := abs_signCov_telescope (β := β) (E := E) (η := η) cS cg J
  have h3 := Finset.sum_le_sum fun j (_ : j ∈ Finset.range J) => hfar j
    (u := fun σ => shrink β ν S F x j σ - shrink β ν S F x (j+1) σ) (fun σ τ hστ => congrArg₂ (· - ·)
      (dependsOn_shrink (β := β) (ν := ν) (F := F) subset_rfl hστ)
      (dependsOn_shrink (β := β) (ν := ν) (F := F) (shrink_subset S x j) hστ))
  have h4 := hfar J (dependsOn_shrink (β := β) (ν := ν) (F := F) subset_rfl)
  rw [← Finset.sum_mul] at h3
  have h5 := abs_flip_le (β := β) (E := E) (hD x) x η
  have h6 : 0 ≤ root β E (D x) η + 2 * b *
      root β E (fun σ => predict β ν S F σ - shrink β ν S F x 0 σ) η :=
    add_nonneg (root_nonneg _ _) (mul_nonneg (mul_nonneg zero_le_two hc) (root_nonneg _ _))
  have h7 := le_mul_of_one_le_right h6 (hK x η)
  rw [abs_div, abs_of_pos hK0, div_le_iff₀ hK0]
  refine (abs_add_le _ _).trans ?_
  change _ + |signCov β E η (lift E (predict β ν S F) η) (g x η)| ≤ _
  linarith only [h0, h1, h2, h3, h4, h5, h7]

/-- The square norm over the environment. -/
theorem IsLoose.fits (hT : IsLoose ν CD S F D) (hβ : 0 ≤ β) (hr : IsReading g b) (hg : IsGibbsState β ν)
    (hdis : Disintegrates β 0 E ν) (hs : ∀ᵐ η ∂(shade E ν).toMeasure, IsSignBound β E q C K η)
    (hC : 0 ≤ C) (hCD : 0 ≤ CD) (hKm : ∀ x, Measurable (K x)) (hK : ∀ x η, 1 ≤ K x η)
    (hF : Continuous F) (hd : DependsOn F ((S : Set Site)ᶜ)) (hJ : 1 ≤ J) (x : Site) :
    Fits (shade E ν).toMeasure (fun η => respond β E g (predict β ν S F) D x η / K x η)
      ((√CD + 2 * b + b * C) *
        (∑ j ∈ Finset.range J, ((2:ℝ) ^ j) ^ (-(q:ℝ)) *
            incr (fun T => gain ν F T) S x (2 * 2 ^ j) +
          ((2:ℝ) ^ J) ^ (-(q:ℝ)) * √(∫ σ, F σ ^ 2 ∂ν.toMeasure))) := by
  let μ := (shade E ν).toMeasure
  let W (T : Finset Site) : ℝ := gain ν F T
  let a (j : ℕ) : ℝ := ((2:ℝ) ^ j) ^ (-(q:ℝ))
  have ha (j : ℕ) : 0 ≤ a j := Real.rpow_nonneg (by positivity) _
  have hc : 0 ≤ b * C := mul_nonneg hr.pos.le hC
  have cP := continuous_predict (β := β) (ν := ν) hF hd
  have cS (j : ℕ) := continuous_shrink (β := β) (ν := ν) hF hd x j
  have dS (j : ℕ) : DependsOn F (((S \ cell x (2 ^ j) : Finset Site) : Set Site)ᶜ) :=
    exterior_mono Finset.sdiff_subset hd
  have s2 (j : ℕ) : S \ cell x (2 * 2 ^ j) = S \ cell x (2 ^ (j+1)) := by rw [pow_succ, mul_comm]
  have hI (j : ℕ) : 0 ≤ incr W S x (2 * 2 ^ j) := incr_nonneg _ _ _ _
  -- the derivative of the prediction itself
  have t1 : Fits μ (root β E (D x)) (√CD * incr W S x (2 * 2 ^ 0)) := by
    refine (fits_root hβ hdis (hT.continuous x)).mono ?_
    by_cases hx : x ∈ frontier S
    · have hn : IsNear S x (2 * 2 ^ 0) := ⟨x, hx, self_mem_cell x _⟩
      rw [incr, ite_eq_left hn, ← Real.sqrt_mul hCD]
      refine Real.sqrt_le_sqrt ((hT.bound x).trans (mul_le_mul_of_nonneg_left ?_ hCD))
      have e1 := gain_mono (ν := ν) hF (Finset.coe_subset.mpr (Finset.union_subset_union
        (subset_refl S) (cell_mono x (by norm_num : 1 ≤ 2 * 2 ^ 0))))
      have e2 := gain_mono (ν := ν) hF (Finset.coe_subset.mpr
        (Finset.sdiff_subset (s := S) (t := cell x (2 * 2 ^ 0))))
      change _ ≤ gain ν F _ - gain ν F _
      linarith only [e1, e2]
    · simp only [hT.zero x hx, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        integral_zero, Real.sqrt_zero]
      exact mul_nonneg (Real.sqrt_nonneg _) (hI 0)
  -- the smallest cube
  have t2 : Fits μ (root β E fun σ => predict β ν S F σ - shrink β ν S F x 0 σ)
      (incr W S x (2 * 2 ^ 0)) := by
    refine (fits_root hβ hdis (cP.sub (cS 0))).mono ?_
    have e := integral_predict_sub_sq hg hF hd (T := S \ cell x (2 ^ 0)) Finset.sdiff_subset
    refine (le_of_eq (congrArg Real.sqrt e)).trans ?_
    exact sqrt_gain_le hg hF hd ((s2 0).subset.trans (shrink_subset S x 0)) Finset.sdiff_subset
      subset_rfl
  -- the larger cubes
  have t3 (j : ℕ) : Fits μ (root β E fun σ => shrink β ν S F x j σ - shrink β ν S F x (j+1) σ)
      (incr W S x (2 * 2 ^ j)) := by
    refine (fits_root hβ hdis ((cS j).sub (cS (j+1)))).mono ?_
    have e := integral_predict_sub_sq hg hF (dS j) (shrink_subset S x j)
    refine (le_of_eq (congrArg Real.sqrt e)).trans ?_
    exact sqrt_gain_le hg hF hd (s2 j).subset (shrink_subset S x j) Finset.sdiff_subset
  have t4 : Fits μ (root β E (shrink β ν S F x J)) √(∫ σ, F σ ^ 2 ∂ν.toMeasure) := by
    refine (fits_root hβ hdis (cS J)).mono (Real.sqrt_le_sqrt ?_)
    exact (integral_predict_sq hg hF (dS J)).trans_le (gain_le hF _)
  have hsum := (t1.add (t2.const_mul (2 * b))).add ((Fits.sum (s := Finset.range J)
    fun j _ => (t3 j).const_mul (b * C * a j)).add
      (t4.const_mul (b * C * a J)))
  have hm : AEStronglyMeasurable (fun η => respond β E g (predict β ν S F) D x η / K x η) μ :=
    ((measurable_respond hβ hr cP hT.continuous x).div (hKm x)).aestronglyMeasurable
  refine (hsum.of_abs_le hm (hs.mono fun η h => h.respond_le hr hC hK hF hd hT.continuous J)).mono ?_
  have h0 : incr W S x (2 * 2 ^ 0) ≤ ∑ j ∈ Finset.range J, a j * incr W S x (2 * 2 ^ j) := by
    refine le_trans (le_of_eq ?_) (Finset.single_le_sum (fun j _ => mul_nonneg (ha j) (hI j))
      (Finset.mem_range.mpr hJ))
    simp [a]
  have h1 (j : ℕ) : |b * C * a j| = b * C * a j :=
    abs_of_nonneg (mul_nonneg hc (ha j))
  have h2 : 0 ≤ a J * √(∫ σ, F σ ^ 2 ∂ν.toMeasure) := mul_nonneg (ha J) (Real.sqrt_nonneg _)
  have h3 : 0 ≤ √CD + 2 * b := add_nonneg (Real.sqrt_nonneg _)
    (mul_nonneg zero_le_two hr.pos.le)
  simp only [h1, abs_of_nonneg (mul_nonneg zero_le_two hr.pos.le), mul_assoc _ (a _), ← Finset.mul_sum]
  have h4 := mul_le_mul_of_nonneg_left h0 h3
  have h5 := mul_nonneg h3 h2
  change _ ≤ _ * (∑ j ∈ Finset.range J, a j * incr W S x (2 * 2 ^ j) + a J * _)
  linarith only [h4, h5]

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Cut
end
