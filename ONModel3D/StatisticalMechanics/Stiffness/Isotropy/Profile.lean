module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FieldSimp

/-! Profiles of a positive mixture of massive propagators in one frequency.
Only a three-point inequality for difference quotients is recorded. With a
finite second moment at infinity it bounds the profile by one propagator,
and equality at a single positive frequency gives equality everywhere. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Isotropy

open Filter
open scoped Topology

/-- The quotient `(g y - g B) / (B² - y²)` removes an additive constant. -/
def slope (g : ℝ → ℝ) (B y : ℝ) : ℝ := (g y - g B) / (B^2 - y^2)

/-- Concavity of the reciprocal as a function of the squared frequency,
written without dividing by the values. -/
def ThreePoint (h : ℝ → ℝ) (a x c : ℝ) : Prop :=
  h x * ((c^2 - x^2) * h c + (x^2 - a^2) * h a) ≤ (c^2 - a^2) * (h a * h c)

/-- A constant plus a positive mixture of `1 / (s + ω²)`. -/
structure IsProfile (g : ℝ → ℝ) : Prop where
  anti : ∀ y B, 0 ≤ y → y < B → g B ≤ g y
  three : ∀ a x c B, 0 ≤ a → a < x → x < c → c < B → ThreePoint (slope g B) a x c

variable {g : ℝ → ℝ} {T : ℝ}

theorem IsProfile.nonneg (h : IsProfile g) (hz : Tendsto g atTop (𝓝 0)) {y : ℝ} (hy : 0 ≤ y) :
    0 ≤ g y :=
  le_of_tendsto hz ((eventually_gt_atTop y).mono fun B hB => h.anti y B hy hB)

private theorem tendsto_slope (hz : Tendsto g atTop (𝓝 0)) (y : ℝ) :
    Tendsto (fun B => B^2 * slope g B y) atTop (𝓝 (g y)) := by
  have hs : Tendsto (fun B : ℝ => B^2) atTop atTop := tendsto_pow_atTop two_ne_zero
  have hi : Tendsto (fun B : ℝ => 1 - y^2 * (B^2)⁻¹) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).sub (hs.inv_tendsto_atTop.const_mul (y^2))
  have ht : Tendsto (fun B => (g y - g B) / (1 - y^2 * (B^2)⁻¹)) atTop (𝓝 (g y)) := by
    have h := (tendsto_const_nhds (x := g y)).sub hz |>.div hi one_ne_zero
    rw [sub_zero, div_one] at h
    exact h
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop (|y|)] with B hB
  have hB0 : 0 < B := (abs_nonneg y).trans_lt hB
  have hd : B^2 - y^2 ≠ 0 := by
    have := sq_lt_sq' (by linarith [neg_abs_le y]) ((le_abs_self y).trans_lt hB)
    exact (sub_pos.mpr this).ne'
  have hd' : 1 - y^2 * (B^2)⁻¹ ≠ 0 := by
    intro hh
    apply hd
    field_simp at hh
    linarith
  rw [slope]
  field_simp

theorem IsProfile.threePoint (h : IsProfile g) (hz : Tendsto g atTop (𝓝 0)) {a x c : ℝ}
    (ha : 0 ≤ a) (hax : a < x) (hxc : x < c) : ThreePoint g a x c := by
  have hs := tendsto_slope hz
  refine le_of_tendsto_of_tendsto
    ((hs x).mul (((hs c).const_mul (c^2 - x^2)).add ((hs a).const_mul (x^2 - a^2))))
    (((hs a).mul (hs c)).const_mul (c^2 - a^2)) ?_
  filter_upwards [eventually_gt_atTop c] with B hB
  have := mul_le_mul_of_nonneg_left (h.three a x c B ha hax hxc hB) (sq_nonneg (B^2))
  calc
    _ = (B^2)^2 * (slope g B x * ((c^2 - x^2) * slope g B c + (x^2 - a^2) * slope g B a)) := by ring
    _ ≤ _ := this
    _ = _ := by ring

/-- The reciprocal grows at least linearly with slope `1 / T`. -/
theorem IsProfile.gap (h : IsProfile g) (hz : Tendsto g atTop (𝓝 0))
    (hT : ∀ ε : ℝ, 0 < ε → ∀ᶠ ω in atTop, ω^2 * g ω ≤ T + ε) {a x : ℝ}
    (ha : 0 ≤ a) (hax : a ≤ x) : (x^2 - a^2) * (g a * g x) ≤ T * (g a - g x) := by
  rcases hax.eq_or_lt with rfl | hax
  · simp
  have hd : 0 ≤ g a - g x := sub_nonneg.mpr (h.anti a x ha hax)
  have key : ∀ ε : ℝ, 0 < ε → (x^2 - a^2) * (g a * g x) ≤ (T + ε) * (g a - g x) := by
    intro ε hε
    have hl : Tendsto (fun B => (T + ε) * (g a - g x) + g B * (x^2 * g x - a^2 * g a)) atTop
        (𝓝 ((T + ε) * (g a - g x))) := by
      simpa using (tendsto_const_nhds (x := (T + ε) * (g a - g x))).add
        (hz.mul_const (x^2 * g x - a^2 * g a))
    refine ge_of_tendsto hl ?_
    filter_upwards [hT ε hε, eventually_gt_atTop x] with B hB hxB
    have h₁ := h.threePoint hz ha hax hxB
    have h₂ := mul_le_mul_of_nonneg_right hB hd
    unfold ThreePoint at h₁
    linear_combination h₁ + h₂
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have h₁ := key (ε / (g a - g x + 1)) (by positivity)
  have h₂ : ε / (g a - g x + 1) * (g a - g x) ≤ ε := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  linear_combination h₁ + h₂

/-- Equality at one positive frequency propagates to all frequencies. -/
theorem IsProfile.rigid (h : IsProfile g) (hz : Tendsto g atTop (𝓝 0))
    (hT : ∀ ε : ℝ, 0 < ε → ∀ᶠ ω in atTop, ω^2 * g ω ≤ T + ε) (hp : 0 < T) (h₀ : 0 < g 0)
    {x : ℝ} (hx : 0 < x) (he : x^2 * (g 0 * g x) = T * (g 0 - g x)) {y : ℝ} (hy : 0 ≤ y) :
    y^2 * (g 0 * g y) = T * (g 0 - g y) := by
  have hgx : 0 < g x := by
    have h₁ : g x * (T + x^2 * g 0) = T * g 0 := by linear_combination he
    exact pos_of_mul_pos_left (h₁ ▸ mul_pos hp h₀) (by positivity)
  have hle : ∀ y, 0 ≤ y → y^2 * (g 0 * g y) ≤ T * (g 0 - g y) := fun y hy => by
    have := h.gap hz hT le_rfl hy
    linear_combination this
  refine le_antisymm (hle y hy) ?_
  rcases le_total y x with hyx | hxy
  · have h₁ := h.gap hz hT hy hyx
    have h₂ : g 0 * ((x^2 - y^2) * (g y * g x)) ≤ g 0 * (T * (g y - g x)) :=
      mul_le_mul_of_nonneg_left h₁ h₀.le
    have h₃ : g x * (T * (g 0 - g y)) ≤ g x * (y^2 * (g 0 * g y)) := by
      linear_combination h₂ - g y * he
    exact le_of_mul_le_mul_left h₃ hgx
  · rcases hxy.eq_or_lt with rfl | hxy
    · exact he.ge
    have h₁ := h.threePoint hz le_rfl hx hxy
    unfold ThreePoint at h₁
    have h₂ := mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ T + x^2 * g 0)
    refine le_of_mul_le_mul_left (a := x^2 * g 0) ?_ (by positivity)
    linear_combination h₂ - ((y^2 - x^2) * g y + x^2 * g 0) * he

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Isotropy
end
