module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Functional.Decay

/-!
# The strip around the mirror

A difference of high order with a step slightly larger than the width of the
strip expresses the value inside by values outside. The error has as many
small factors as the order of the difference.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Functional

open Filter QFTInfra.Foundation

variable {E D : Word → ℝ} {g q : ℝ} {P : Word}

/-- Moving the bond is moving the word in the opposite direction. -/
theorem move_bond (h : Source E D g q) {r : ℝ} (hP : Separated P) (hr : ∀ a ∈ P, ‖a.2‖ ≤ r)
    {x y : Point 2} (hx : r < ‖x - y‖) :
    D (bondAt 0 y + shift x P) = normal D P (x - y) := by
  have hs := bond_separated hP hr hx 0
  have he : shift y (bondAt 0 0 + shift (x - y) P) = bondAt 0 y + shift x P := by
    rw [shift_add_word, shift_bondAt, zero_add, shift_shift, sub_add_cancel]
  rw [← he]
  exact h.shift _ y hs

/-- One value as a difference minus the values at the later points. -/
theorem difference_split (k : ℕ) (h : Point 2) (F : Point 2 → ℝ) (z : Point 2) :
    F z = difference k h F z -
      ∑ j ∈ Finset.range k, (-1 : ℝ) ^ (j + 1) * k.choose (j + 1) * F (z + ((j + 1 : ℕ) : ℝ) • h) := by
  rw [difference, Finset.sum_range_succ']
  simp

theorem later_sum {k : ℕ} {f : ℕ → ℝ} {A : ℝ} (hA : 0 ≤ A) (h : ∀ j < k, |f (j + 1)| ≤ A) :
    |∑ j ∈ Finset.range k, (-1 : ℝ) ^ (j + 1) * k.choose (j + 1) * f (j + 1)| ≤ 2 ^ k * A := by
  have hc : ∑ j ∈ Finset.range k, (k.choose (j + 1) : ℝ) ≤ 2 ^ k := by
    have hs := Finset.sum_range_succ' (fun j => k.choose j) k
    rw [Nat.sum_range_choose] at hs
    exact_mod_cast (by omega : ∑ j ∈ Finset.range k, k.choose (j + 1) ≤ 2 ^ k)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ j ∈ Finset.range k, (k.choose (j + 1) : ℝ) * A := by
      refine Finset.sum_le_sum fun j hj => ?_
      rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, Nat.abs_cast]
      exact mul_le_mul_of_nonneg_left (h j (Finset.mem_range.mp hj)) (Nat.cast_nonneg _)
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right hc hA

/-- The normal bond decays faster than the inverse square in all directions. -/
theorem normal_decay (hE : Mean E) (h : Source E D g q) (hm : Magnetic P) (hP : Separated P)
    (he : Even (Multiset.card P)) (hn : E P ≠ 0) :
    ∃ C R₀ : ℝ, 0 < C ∧ 1 ≤ R₀ ∧ ∀ x : Point 2, R₀ ≤ ‖x‖ →
      |normal D P x| ≤ C * ‖x‖ ^ (-(1 + g)) := by
  have hg := h.even_power
  let θ := (3 + g) / (2 + 2 * g)
  have hθ : θ < 1 := by
    rw [div_lt_one (by linarith)]
    linarith
  have hθ₀ : 0 < θ := div_pos (by linarith) (by linarith)
  obtain ⟨k, hk⟩ := exists_nat_ge (1 / (1 - θ))
  have hk' : 1 ≤ (1 - θ) * k := by
    rw [div_le_iff₀ (by linarith)] at hk
    linarith
  obtain ⟨r, hr, hPr⟩ := exists_extent P
  obtain ⟨C₁, d₁, hC₁, hd₁, hb₁⟩ := side_bound hE h hm hP he hn
  obtain ⟨C₂, d₂, hC₂, hd₂, hb₂⟩ := h.bond_difference P hm hP he k
  have hlim : Tendsto (fun R : ℝ => R ^ θ) atTop atTop := tendsto_rpow_atTop hθ₀
  have hsmall : ∀ᶠ R : ℝ in atTop, 6 * (k + 1) * R ^ θ ≤ R := by
    have ht := (tendsto_rpow_atTop (sub_pos.mpr hθ)).eventually_ge_atTop (6 * ((k : ℝ) + 1))
    filter_upwards [ht, eventually_gt_atTop 0] with R hR hp
    calc
      _ ≤ R ^ (1 - θ) * R ^ θ := mul_le_mul_of_nonneg_right hR (by positivity)
      _ = R := by rw [← Real.rpow_add hp, sub_add_cancel, Real.rpow_one]
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp ((hlim.eventually_ge_atTop d₁).and
    (hsmall.and (eventually_ge_atTop (max d₂ (2 * r + 1)))))
  refine ⟨C₂ * 3 ^ k + 2 ^ k * (4 * C₁) + C₁, max R₀ 1, by positivity, le_max_right _ _, ?_⟩
  intro x hx
  obtain ⟨h₁, h₂, h₃⟩ := hR₀ ‖x‖ ((le_max_left _ _).trans hx)
  have hx₁ : 1 ≤ ‖x‖ := (le_max_right _ _).trans hx
  have hp : 0 < ‖x‖ := by linarith only [hx₁]
  have h₄ : d₂ ≤ ‖x‖ := (le_max_left _ _).trans h₃
  have h₅ : 2 * r + 1 ≤ ‖x‖ := (le_max_right _ _).trans h₃
  set R := ‖x‖ with hRx
  set d := R ^ θ with hdx
  have hd : 0 < d := by positivity
  have hpow : R ^ 2 * d ^ (-(2 + 2 * g)) = R ^ (-(1 + g)) := by
    rw [hdx, ← Real.rpow_mul hp.le, ← Real.rpow_two, ← Real.rpow_add hp]
    congr 1
    dsimp only [θ]
    field_simp
    ring
  by_cases hs : d ≤ |x 0|
  · refine (hb₁ x R d h₁ le_rfl hs).trans ?_
    rw [mul_assoc, hpow]
    gcongr
    linarith only [(by positivity : 0 ≤ C₂ * 3 ^ k + 2 ^ k * (4 * C₁))]
  rw [not_le] at hs
  let e : Point 2 := Pi.single 0 (-(3 * d))
  have hen : ‖e‖ = 3 * d := by
    simp only [e, Pi.norm_single, norm_neg, Real.norm_eq_abs]
    exact abs_of_pos (by positivity)
  have hkd : 6 * (k : ℝ) * d ≤ R := by nlinarith only [h₂, hd]
  have hpt (j : ℕ) (hj : j ≤ k) : r < ‖x - (j : ℝ) • e‖ ∧ ‖x - (j : ℝ) • e‖ ≤ 2 * R := by
    have hje : ‖(j : ℝ) • e‖ ≤ R / 2 := by
      rw [norm_smul, hen, Real.norm_eq_abs, Nat.abs_cast]
      have hj' : (j : ℝ) ≤ k := Nat.cast_le.mpr hj
      nlinarith only [hkd, hd, mul_le_mul_of_nonneg_right hj' hd.le]
    constructor
    · have ht := norm_sub_norm_le x ((j : ℝ) • e)
      linarith only [ht, hje, h₅, hRx]
    · exact (norm_sub_le _ _).trans (by linarith only [hje, hp, hRx])
  have hval (j : ℕ) (hj : j ≤ k) : D (bondAt 0 ((0 : Point 2) + (j : ℝ) • e) + shift x P) =
      normal D P (x - (j : ℝ) • e) := by
    rw [zero_add]
    exact move_bond h hP hPr (hpt j hj).1
  have hsplit := difference_split k e (fun z => D (bondAt 0 z + shift x P)) 0
  have hdiff := hb₂ 0 0 x e R R h₄ (by rw [norm_zero]; exact hp.le) le_rfl
    (by rw [dist_zero_left]) (by rw [hen]; linarith only [hkd])
  have hfirst : |difference k e (fun z => D (bondAt 0 z + shift x P)) 0| ≤
      C₂ * 3 ^ k * R ^ (-(1 + g)) := by
    refine hdiff.trans ?_
    rw [hen, max_eq_right (by linarith only [h₁, hd₁, hd] : 1 ≤ 3 * d)]
    have hq : (3 * d / R) ^ k = 3 ^ k * R ^ (-((1 - θ) * k)) := by
      rw [mul_div_assoc, mul_pow, show d / R = R ^ (-(1 - θ)) by
        rw [hdx, neg_sub, Real.rpow_sub_one hp.ne'], ← Real.rpow_natCast (R ^ (-(1 - θ))),
        ← Real.rpow_mul hp.le, neg_mul]
    rw [hq]
    calc
      _ = C₂ * 3 ^ k * R ^ (2 + -((1 - θ) * k) + -(2 + g)) := by
        rw [Real.rpow_add hp, Real.rpow_add hp, Real.rpow_two]
        ring
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact Real.rpow_le_rpow_of_exponent_le hx₁ (by linarith only [hk'])
  have hlater := later_sum (k := k)
    (f := fun j => D (bondAt 0 ((0 : Point 2) + (j : ℝ) • e) + shift x P))
    (A := 4 * C₁ * R ^ (-(1 + g))) (by positivity) fun j hj => by
      rw [hval (j + 1) hj]
      have hc : d ≤ |(x - ((j + 1 : ℕ) : ℝ) • e) 0| := by
        have h₀ : (x - ((j + 1 : ℕ) : ℝ) • e) 0 = x 0 + ((j : ℝ) + 1) * (3 * d) := by
          simp [e]
        rw [h₀]
        refine le_trans ?_ (le_abs_self _)
        have hl := (abs_lt.mp hs).1
        nlinarith only [hl, hd, mul_nonneg (Nat.cast_nonneg (α := ℝ) j) hd.le]
      refine (hb₁ _ (2 * R) d h₁ (hpt (j + 1) hj).2 hc).trans_eq ?_
      rw [mul_pow, ← hpow]
      ring
  have h₀ : normal D P x = D (bondAt 0 (0 : Point 2) + shift x P) := rfl
  rw [h₀]
  change D (bondAt 0 (0 : Point 2) + shift x P) = _ at hsplit
  rw [hsplit]
  refine (abs_sub _ _).trans ((add_le_add hfirst hlater).trans ?_)
  have hR : 0 ≤ C₁ * R ^ (-(1 + g)) := by positivity
  linarith only [hR]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Functional
end
