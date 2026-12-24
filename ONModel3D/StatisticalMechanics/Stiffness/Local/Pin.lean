module

public import ONModel3D.StatisticalMechanics.Stiffness.Local.Field
public import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith

/-! Raising a nonnegative field on a finite set increases each mean by at most the
sum of the truncated two-point functions to that set. The bound does not depend
on the new field, so it also holds when the spins of the set are pinned to the
positive sign. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Local

open Filter
open ConstructiveQFT.Model.Ising3D.ScalingLimit.DSS
open scoped Classical Topology

variable {V : Type} [Fintype V] {J : V → V → ℝ} {h k : V → ℝ} {S : Finset V}
  {f : (V → Bool) → ℝ}

theorem mean_site_le (hJ : ∀ i j, 0 ≤ J i j) (hh : ∀ i, 0 ≤ h i) (z i : V) {t : ℝ}
    (ht : 0 ≤ t) : mean J (h + fieldAt z t) i - mean J h i ≤ truncated J h i z := by
  have hd := sub_nonneg.mpr (pinMean_mono J hJ h z i)
  have hm := mean_nonneg J hJ h hh z
  have h1 := mean_lt_one J h z
  have hq : 0 ≤ Real.tanh t := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_nonneg (Real.sinh_nonneg_iff.mpr ht) (Real.cosh_pos t).le
  have hq1 : Real.tanh t ≤ 1 := by
    rw [Real.tanh_eq_sinh_div_cosh, div_le_one (Real.cosh_pos t)]
    exact (Real.sinh_lt_cosh t).le
  have he : mean J (h + fieldAt z t) i - mean J h i =
      (mean J (h + fieldAt z t) z - mean J h z) *
        ((pinMean J h z true i - pinMean J h z false i) / 2) := by
    rw [mean_affine J (h + fieldAt z t) z i, mean_affine J h z i]
    simp only [pinMean_shift]
    ring
  have hs : mean J (h + fieldAt z t) z - mean J h z ≤ 1 - mean J h z ^ 2 := by
    have hp : 0 < 1 + mean J h z * Real.tanh t := by positivity
    rw [mean_field_update, sub_le_iff_le_add, div_le_iff₀ hp]
    nlinarith [mul_nonneg hm hq, mul_nonneg (mul_nonneg hm hq) (sub_nonneg.mpr h1.le),
      mul_nonneg (sub_nonneg.mpr hq1) (sub_nonneg.mpr h1.le),
      mul_nonneg (mul_nonneg (mul_nonneg hm hq) hm) (sub_nonneg.mpr h1.le),
      mul_nonneg (mul_nonneg (sub_nonneg.mpr hq1) (sub_nonneg.mpr h1.le)) hm]
  rw [truncated, covariance_identity, he, mul_div_assoc]
  exact mul_le_mul_of_nonneg_right hs (div_nonneg hd zero_le_two)

/-- The response of a mean to an arbitrary increase of the field on `S`. -/
theorem mean_sub_le (hJ : ∀ i j, 0 ≤ J i j) (hh : ∀ i, 0 ≤ h i) (hhk : h ≤ k)
    (hS : ∀ i ∉ S, k i = h i) (i : V) :
    mean J k i - mean J h i ≤ ∑ z ∈ S, truncated J h i z := by
  induction S using Finset.induction_on generalizing h with
  | empty =>
    rw [show k = h from funext fun i => hS i (Finset.notMem_empty i)]
    simp
  | insert z S hz ih =>
    let l := h + fieldAt z (k z - h z)
    have hl : h ≤ l := le_add_of_nonneg_right fun x => by
      by_cases hx : x = z
      · subst hx
        simpa using hhk x
      · simp [hx]
    have hlk : l ≤ k := fun x => by
      by_cases hx : x = z
      · subst hx
        simp [l]
      · simpa [l, hx] using hhk x
    have h1 := ih (fun x => (hh x).trans (hl x)) hlk fun x hx => by
      by_cases hxz : x = z
      · subst hxz
        simp [l]
      · simpa [l, hxz] using hS x (by simp [hx, hxz])
    have h2 := mean_site_le hJ hh z i (sub_nonneg.mpr (hhk z))
    have h3 := Finset.sum_le_sum fun x (_ : x ∈ S) => truncated_anti_field hJ hh hl i x
    rw [Finset.sum_insert hz]
    change mean J l i - _ ≤ _ at h2
    linarith only [h1, h2, h3]

/-- The expectation given that all spins of `S` are positive. -/
def pinned (J : V → V → ℝ) (h : V → ℝ) (S : Finset V) (f : (V → Bool) → ℝ) : ℝ :=
  (∑ σ, mass J h σ * (if ∀ z ∈ S, σ z = true then f σ else 0)) /
    ∑ σ, mass J h σ * (if ∀ z ∈ S, σ z = true then 1 else 0)

/-- Pinning as a quotient of two averages. -/
theorem pinned_eq_div (J : V → V → ℝ) (h : V → ℝ) (S : Finset V) (f : (V → Bool) → ℝ) :
    pinned J h S f = average J h (fun σ => if ∀ z ∈ S, σ z = true then f σ else 0) /
      average J h fun σ => if ∀ z ∈ S, σ z = true then 1 else 0 :=
  (div_div_div_cancel_right₀ (part_pos J h).ne' _ _).symm

/-- A field of strength `t` on `S` only. -/
def fieldOn (S : Finset V) (t : ℝ) (i : V) : ℝ := if i ∈ S then t else 0

theorem tendsto_pinned (J : V → V → ℝ) (h : V → ℝ) (S : Finset V) (f : (V → Bool) → ℝ) :
    Tendsto (fun t => average J (h + fieldOn S t) f) atTop (𝓝 (pinned J h S f)) := by
  have hm (t : ℝ) (σ : V → Bool) : mass J (h + fieldOn S t) σ =
      Real.exp (t * S.card) * (mass J h σ * ∏ z ∈ S, if σ z = true then 1 else Real.exp (-2 * t)) := by
    rw [mass_field_add, mul_left_comm]
    congr 1
    have : t * S.card = ∑ z ∈ S, t := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    rw [this, Real.exp_sum, Real.exp_sum S, ← Finset.prod_mul_distrib]
    simp only [fieldOn, ite_mul, zero_mul]
    rw [← Finset.prod_subset (Finset.subset_univ S) fun x _ hx => by simp [hx]]
    refine Finset.prod_congr rfl fun z hz => ?_
    cases σ z
    · simp only [hz, ite_true, sgn, Bool.false_eq_true, ite_false, ← Real.exp_add]
      congr 1
      ring
    · simp [hz, sgn]
  have hw (σ : V → Bool) : Tendsto (fun t : ℝ => mass J h σ *
      ∏ z ∈ S, if σ z = true then 1 else Real.exp (-2 * t)) atTop
      (𝓝 (mass J h σ * if ∀ z ∈ S, σ z = true then 1 else 0)) := by
    refine Tendsto.const_mul _ ?_
    have : (if ∀ z ∈ S, σ z = true then (1 : ℝ) else 0) =
        ∏ z ∈ S, if σ z = true then 1 else 0 := by
      by_cases ha : ∀ z ∈ S, σ z = true
      · rw [ite_eq_left ha, Finset.prod_congr rfl fun z hz => ite_eq_left (ha z hz), Finset.prod_const_one]
      · rw [ite_eq_right ha]
        push Not at ha
        obtain ⟨z, hz, hn⟩ := ha
        exact (Finset.prod_eq_zero hz (ite_eq_right hn)).symm
    rw [this]
    refine tendsto_finsetProd _ fun z _ => ?_
    split_ifs
    · exact tendsto_const_nhds
    · exact Real.tendsto_exp_atBot.comp
        ((tendsto_const_mul_atBot_of_neg (by norm_num)).mpr tendsto_id)
  have hpos : 0 < ∑ σ, mass J h σ * (if ∀ z ∈ S, σ z = true then (1 : ℝ) else 0) := by
    refine Finset.sum_pos' (fun σ _ => mul_nonneg (mass_pos J h σ).le (by split_ifs <;> simp))
      ⟨fun _ => true, Finset.mem_univ _, ?_⟩
    simpa using mass_pos J h fun _ => true
  have hlim := (tendsto_finsetSum Finset.univ fun σ (_ : σ ∈ Finset.univ) =>
    (hw σ).mul_const (f σ)).div (tendsto_finsetSum Finset.univ fun σ _ => hw σ) hpos.ne'
  refine (hlim.congr fun t => ?_).trans_eq ?_
  · simp only [average, part, hm, mul_assoc, ← Finset.mul_sum]
    rw [mul_div_mul_left _ _ (Real.exp_pos _).ne']
    simp only [Pi.div_apply]
  · simp only [pinned, mul_assoc, ite_mul, one_mul, zero_mul]

omit [Fintype V] in
theorem le_add_fieldOn (h : V → ℝ) (S : Finset V) {t : ℝ} (ht : 0 ≤ t) : h ≤ h + fieldOn S t :=
  le_add_of_nonneg_right fun i => by
    unfold fieldOn
    split_ifs
    exacts [ht, le_rfl]

/-- Pinning increases every increasing observable. -/
theorem average_le_pinned (hJ : ∀ i j, 0 ≤ J i j) (h : V → ℝ) (S : Finset V)
    (hf : Monotone f) : average J h f ≤ pinned J h S f :=
  ge_of_tendsto (tendsto_pinned J h S f) (eventually_atTop.mpr
    ⟨0, fun _ ht => average_mono hJ (le_add_fieldOn h S ht) hf⟩)

/-- Pinning decreases truncated two-point functions. -/
theorem pinned_truncated_le (hJ : ∀ i j, 0 ≤ J i j) (hh : ∀ i, 0 ≤ h i) (S : Finset V)
    (i j : V) : pinned J h S (fun σ => sgn (σ i) * sgn (σ j)) -
      pinned J h S (fun σ => sgn (σ i)) * pinned J h S (fun σ => sgn (σ j)) ≤
        truncated J h i j :=
  le_of_tendsto ((tendsto_pinned J h S _).sub ((tendsto_pinned J h S _).mul
    (tendsto_pinned J h S _))) (eventually_atTop.mpr
      ⟨0, fun _ ht => truncated_anti_field hJ hh (le_add_fieldOn h S ht) i j⟩)

/-- The cost of pinning the spins of `S` for a bounded local observable. -/
theorem abs_pinned_sub_le (hJ : ∀ i j, 0 ≤ J i j) (hh : ∀ i, 0 ≤ h i) (S : Finset V)
    {A : Finset V} {B : ℝ} (hA : DependsOn f (A : Set V)) (hf : ∀ σ, |f σ| ≤ B) :
    |pinned J h S f - average J h f| ≤ B * ∑ i ∈ A, ∑ z ∈ S, truncated J h i z := by
  have hB : 0 ≤ B := (abs_nonneg _).trans (hf fun _ => true)
  refine le_of_tendsto ((tendsto_pinned J h S f).sub_const _).abs (eventually_atTop.mpr
    ⟨0, fun t ht => (abs_average_sub_le hJ (le_add_fieldOn h S ht) hA hf).trans ?_⟩)
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) hB
  exact mean_sub_le hJ hh (le_add_fieldOn h S ht) (fun x hx => by simp [fieldOn, hx]) i

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Local
end
