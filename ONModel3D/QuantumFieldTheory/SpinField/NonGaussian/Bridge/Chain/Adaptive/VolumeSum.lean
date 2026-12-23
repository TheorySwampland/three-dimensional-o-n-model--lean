module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Adaptive.Volume

/-! The mean number of sites whose windows lose half of their mass to a complete bridge. The two exchanged pairs are summed over the window, the site and the terminal vertex. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Adaptive

open MeasureTheory
open scoped Classical
variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] (g : Graph I E) {q r : I → ℝ}
  {D D' : Finset I} {Q : I → Finset I} {R K T : ℝ} {τ : I → ℝ}

omit [DecidableEq I] in
/-- The number of bad sites is paid by the losses in their windows. -/
theorem bad_count (hR : 0 < R) (h : ∀ x ∈ D, R ≤ around g Q q x) (hr : r ≤ q) :
    ((D.filter fun x => x ∈ bad g Q q r).card:ℝ) ≤
      ∑ x ∈ D, ∑ z ∈ Q x, 2/R * (response g q x z - response g r x z) := by
  rw [Finset.card_filter,Nat.cast_sum]
  refine Finset.sum_le_sum fun x hx => ?_
  rw [← Finset.mul_sum,Finset.sum_sub_distrib]
  change _ ≤ 2/R * (around g Q q x - around g Q r x)
  have hm := around_mono g (Q := Q) hr x
  split_ifs with hb
  · have hb' : 2 * around g Q r x < around g Q q x := hb
    have := h x hx
    rw [Nat.cast_one,div_mul_eq_mul_div,le_div_iff₀ hR]
    linarith only [hb',this]
  · rw [Nat.cast_zero]
    exact mul_nonneg (by positivity) (sub_nonneg.mpr hm)

/-- The mean number of bad sites for one pair of end vertices. -/
theorem bad_one (hq : 0 ≤ q) (hR : 0 < R) (h : ∀ x ∈ D, R ≤ around g Q q x) (a b : I) :
    ∫ t, ((D.filter fun x => x ∈ bad g Q q (t 0)).card:ℝ) ∂Marked.law g q a b ≤
      ∑ x ∈ D, ∑ z ∈ Q x, 1/R * (response g q a x * response g q b z +
        response g q a z * response g q b x) := by
  have hf := Marked.law_finite g a b hq
  let μ := Marked.law g q a b
  let F (x z : I) (t : History I) : ℝ := 2/R * (response g q x z - response g (t 0) x z)
  have hi (x z : I) : Integrable (F x z) μ :=
    ((integrable_const _).sub (integrable_leg g hq a b x z)).const_mul _
  have hi' (x : I) : Integrable (fun t => ∑ z ∈ Q x, F x z t) μ :=
    integrable_finsetSum _ fun z _ => hi x z
  have h₁ : ∫ t, ((D.filter fun x => x ∈ bad g Q q (t 0)).card:ℝ) ∂μ ≤
      ∫ t, ∑ x ∈ D, ∑ z ∈ Q x, F x z t ∂μ :=
    integral_mono_of_nonneg (.of_forall fun _ => Nat.cast_nonneg _)
      (integrable_finsetSum _ fun x _ => hi' x)
      ((Marked.law_bound g a b hq).mono fun t ht => bad_count g hR h ht.2)
  have h₂ : ∫ t, ∑ x ∈ D, ∑ z ∈ Q x, F x z t ∂μ = ∑ x ∈ D, ∑ z ∈ Q x, ∫ t, F x z t ∂μ := by
    rw [integral_finsetSum _ fun x _ => hi' x]
    exact Finset.sum_congr rfl fun x _ => integral_finsetSum _ fun z _ => hi x z
  refine h₁.trans (h₂.le.trans (Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun z _ => ?_))
  have h₃ : ∫ t, F x z t ∂μ = 2/R * (response g q a b * response g q x z -
      ∫ t, response g (t 0) x z ∂μ) := by
    have h₄ : ∫ t, F x z t ∂μ = 2/R * ∫ t, (response g q x z - response g (t 0) x z) ∂μ :=
      integral_const_mul _ _
    rw [h₄,integral_sub (integrable_const _) (integrable_leg g hq a b x z),integral_const,smul_eq_mul]
    congr 3
    exact Marked.law_real g a b hq
  have := mul_le_mul_of_nonneg_left (loss_pair g hq a b x z) (by positivity : 0 ≤ 1/R)
  rw [h₃]
  refine le_of_eq_of_le ?_ this
  ring

/-- The mean number of bad sites, summed over the terminal vertices. -/
theorem bad_sum (hq : 0 ≤ q) (hR : 0 < R) (h : ∀ x ∈ D, R ≤ around g Q q x) (hD : D ⊆ D')
    (hQ : ∀ x ∈ D, Q x ⊆ D') (hs : ∀ x z, z ∈ Q x → x ∈ Q z)
    (hK : ∀ x ∈ D', ((Q x).card:ℝ) ≤ K) (hτ : 0 ≤ τ)
    (hT : ∀ z ∈ D', ∑ b, τ b * response g q b z ≤ T) (a : I) :
    ∑ b, τ b * ∫ t, ((D.filter fun x => x ∈ bad g Q q (t 0)).card:ℝ) ∂Marked.law g q a b ≤
      2*K*T/R * ∑ x ∈ D', response g q a x := by
  have hn (x : I) : 0 ≤ response g q a x := response_nonneg ..
  have hT₀ {z : I} (hz : z ∈ D') : 0 ≤ T :=
    (Finset.sum_nonneg fun b _ => mul_nonneg (hτ b) (response_nonneg ..)).trans (hT z hz)
  refine (Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (bad_one g hq hR h a b) (hτ b)).trans ?_
  have he : ∑ b, τ b * ∑ x ∈ D, ∑ z ∈ Q x, 1/R * (response g q a x * response g q b z +
      response g q a z * response g q b x) = ∑ x ∈ D, ∑ z ∈ Q x, 1/R *
        (response g q a x * ∑ b, τ b * response g q b z +
          response g q a z * ∑ b, τ b * response g q b x) := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [← Finset.sum_add_distrib,Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by ring
  rw [he]
  have h₁ : ∑ x ∈ D, ∑ z ∈ Q x, 1/R * (response g q a x * ∑ b, τ b * response g q b z +
      response g q a z * ∑ b, τ b * response g q b x) ≤
        T/R * (∑ x ∈ D, ∑ z ∈ Q x, response g q a x + ∑ x ∈ D, ∑ z ∈ Q x, response g q a z) := by
    rw [← Finset.sum_add_distrib,Finset.mul_sum]
    refine Finset.sum_le_sum fun x hx => ?_
    rw [← Finset.sum_add_distrib,Finset.mul_sum]
    refine Finset.sum_le_sum fun z hz => ?_
    have k₁ := mul_le_mul_of_nonneg_left (hT z (hQ x hx hz)) (hn x)
    have k₂ := mul_le_mul_of_nonneg_left (hT x (hD hx)) (hn z)
    refine (mul_le_mul_of_nonneg_left (add_le_add k₁ k₂) (by positivity : 0 ≤ 1/R)).trans_eq ?_
    ring
  have h₂ : ∑ x ∈ D, ∑ z ∈ Q x, response g q a x ≤ K * ∑ x ∈ D', response g q a x := by
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum fun x hx => ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg hD fun x hx _ =>
        mul_nonneg ((Nat.cast_nonneg _).trans (hK x hx)) (hn x))
    rw [Finset.sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (hK x (hD hx)) (hn x)
  have h₃ : ∑ x ∈ D, ∑ z ∈ Q x, response g q a z ≤ K * ∑ x ∈ D', response g q a x := by
    have hc : ∑ x ∈ D, ∑ z ∈ Q x, response g q a z =
        ∑ z ∈ D', ∑ x ∈ D.filter (fun x => z ∈ Q x), response g q a z := by
      refine Finset.sum_comm' fun x z => ?_
      rw [Finset.mem_filter]
      exact ⟨fun h => ⟨h,hQ x h.1 h.2⟩,fun h => h.1⟩
    rw [hc,Finset.mul_sum]
    refine Finset.sum_le_sum fun z hz => ?_
    rw [Finset.sum_const,nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right (le_trans (Nat.cast_le.mpr (Finset.card_le_card fun x hx => ?_))
      (hK z hz)) (hn z)
    exact hs x z (Finset.mem_filter.mp hx).2
  rcases D'.eq_empty_or_nonempty with rfl | ⟨z,hz⟩
  · rw [Finset.subset_empty.mp hD]
    simp
  refine h₁.trans ((mul_le_mul_of_nonneg_left (add_le_add h₂ h₃) (div_nonneg (hT₀ hz) hR.le)).trans_eq ?_)
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Adaptive
end