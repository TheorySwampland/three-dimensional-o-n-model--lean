module

public import ONModel3D.StatisticalMechanics.Stiffness.Local.Word
import Mathlib.Tactic.Linarith

/-! Sign and size of the second derivatives of the logarithm of the density of the
quadrant angles. They are nonnegative at different sites. Up to the direct
nearest-neighbour term they are covariances of two local scores, so they are
bounded by the truncated two-point functions near the two sites. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Local

open MeasureTheory
open Mark (Axes)
open Color (amplitude swirl swirlAt)
open QFTModel.ONModel3D.StatisticalMechanics.Directional (adjacent)
open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin (sign)
open scoped Classical InnerProductSpace

variable {N : ℕ+} {β s : ℝ} {E : Axes N} {v : Option (Finset Site)} {η : SpinConfiguration N}
  {x y : Site}

/-- The two parts of the score are functions of one colour each. -/
theorem score_split (β s : ℝ) (E : Axes N) (v : Option (Finset Site)) (x : Site)
    (η : SpinConfiguration N) : ∃ X Y : (Site → Bool) → ℝ, Continuous X ∧ Continuous Y ∧
      (∀ p, score β s E v x η p = Y p.2 - X p.1) ∧
      X = (fun ω => amplitude E.q η x * tension β s v (amplitude E.p η) x ω) ∧
      Y = fun ζ => amplitude E.p η x * tension β s v (amplitude E.q η) x ζ :=
  ⟨_, _, continuous_const.mul (continuous_tension _ _ _ _ _),
    continuous_const.mul (continuous_tension _ _ _ _ _), fun _ => rfl, rfl, rfl⟩

/-- Covariances of functions of single colours add over independent colours. -/
theorem cov_split {P Q : ProbabilityMeasure (Site → Bool)} {X Y X' Y' : (Site → Bool) → ℝ}
    (hX : Continuous X) (hY : Continuous Y) (hX' : Continuous X') (hY' : Continuous Y') :
    ∫ p, (Y p.2 - X p.1) * (Y' p.2 - X' p.1) ∂P.toMeasure.prod Q.toMeasure -
      (∫ p, (Y p.2 - X p.1) ∂P.toMeasure.prod Q.toMeasure) *
        ∫ p, (Y' p.2 - X' p.1) ∂P.toMeasure.prod Q.toMeasure =
    (∫ ζ, Y ζ * Y' ζ ∂Q.toMeasure - (∫ ζ, Y ζ ∂Q.toMeasure) * ∫ ζ, Y' ζ ∂Q.toMeasure) +
      (∫ ω, X ω * X' ω ∂P.toMeasure - (∫ ω, X ω ∂P.toMeasure) * ∫ ω, X' ω ∂P.toMeasure) := by
  have hi {f : Tables → ℝ} (hf : Continuous f) : Integrable f (P.toMeasure.prod Q.toMeasure) :=
    hf.integrable_of_hasCompactSupport (.of_compactSpace _)
  have h2 (F : (Site → Bool) → ℝ) : ∫ p, F p.2 ∂P.toMeasure.prod Q.toMeasure =
      ∫ ζ, F ζ ∂Q.toMeasure := by
    simpa using integral_prod_mul (μ := P.toMeasure) (ν := Q.toMeasure) (fun _ => (1 : ℝ)) F
  have h1 (F : (Site → Bool) → ℝ) : ∫ p, F p.1 ∂P.toMeasure.prod Q.toMeasure =
      ∫ ω, F ω ∂P.toMeasure := by
    simpa using integral_prod_mul (μ := P.toMeasure) (ν := Q.toMeasure) F fun _ => (1 : ℝ)
  have h3 (F G : (Site → Bool) → ℝ) : ∫ p, F p.1 * G p.2 ∂P.toMeasure.prod Q.toMeasure =
      (∫ ω, F ω ∂P.toMeasure) * ∫ ζ, G ζ ∂Q.toMeasure := integral_prod_mul F G
  have c1 {F : (Site → Bool) → ℝ} (h : Continuous F) : Continuous fun p : Tables => F p.1 :=
    h.comp continuous_fst
  have c2 {F : (Site → Bool) → ℝ} (h : Continuous F) : Continuous fun p : Tables => F p.2 :=
    h.comp continuous_snd
  have i1 := hi (f := fun p => Y p.2 * Y' p.2) ((c2 hY).mul (c2 hY'))
  have i2 := hi (f := fun p => X p.1 * X' p.1) ((c1 hX).mul (c1 hX'))
  have i3 := hi (f := fun p => X p.1 * Y' p.2) ((c1 hX).mul (c2 hY'))
  have i4 := hi (f := fun p => X' p.1 * Y p.2) ((c1 hX').mul (c2 hY))
  have i5 : Integrable (fun p : Tables => Y p.2 * Y' p.2 + X p.1 * X' p.1)
      (P.toMeasure.prod Q.toMeasure) := i1.add i2
  have i6 : Integrable (fun p : Tables => X p.1 * Y' p.2 + X' p.1 * Y p.2)
      (P.toMeasure.prod Q.toMeasure) := i3.add i4
  have e (p : Tables) : (Y p.2 - X p.1) * (Y' p.2 - X' p.1) =
      (Y p.2 * Y' p.2 + X p.1 * X' p.1) - (X p.1 * Y' p.2 + X' p.1 * Y p.2) := by ring
  simp only [e]
  rw [integral_sub i5 i6, integral_add i1 i2, integral_add i3 i4,
    integral_sub (hi (c2 hY)) (hi (c1 hX)), integral_sub (hi (c2 hY')) (hi (c1 hX')),
    h2 fun ζ => Y ζ * Y' ζ, h1 fun ω => X ω * X' ω, h3, h3, h2, h1, h2, h1]
  ring

/-- The mean of the direct term at two different sites. -/
theorem integral_scoreSlope (β s : ℝ) (E : Axes N) (v : Option (Finset Site)) (hxy : x ≠ y)
    (η : SpinConfiguration N) : ∫ p, scoreSlope β s E v x y η p ∂pairLaw β s E v η =
      if y ∈ adjacent x ∧ (Free v x ∨ Free v y) then
        β * (amplitude E.p η x * amplitude E.p η y *
            ∫ ζ, word [x, y] ζ ∂(single β s v (amplitude E.q η)).toMeasure +
          amplitude E.q η x * amplitude E.q η y *
            ∫ ω, word [x, y] ω ∂(single β s v (amplitude E.p η)).toMeasure) else 0 := by
  have hw (ω : Site → Bool) : sign (ω x) * sign (ω y) = word [x, y] ω := by simp [word]
  simp only [scoreSlope, hxy, ite_false, zero_add, hw]
  split_ifs
  · have h1 : ∫ p : Tables, word [x, y] p.1 ∂pairLaw β s E v η =
        ∫ ω, word [x, y] ω ∂(single β s v (amplitude E.p η)).toMeasure := by
      rw [pairLaw]
      simpa using integral_prod_mul (μ := (single β s v (amplitude E.p η)).toMeasure)
        (ν := (single β s v (amplitude E.q η)).toMeasure) (word [x, y]) fun _ => (1 : ℝ)
    have h2 : ∫ p : Tables, word [x, y] p.2 ∂pairLaw β s E v η =
        ∫ ω, word [x, y] ω ∂(single β s v (amplitude E.q η)).toMeasure := by
      rw [pairLaw]
      simpa using integral_prod_mul (μ := (single β s v (amplitude E.p η)).toMeasure)
        (ν := (single β s v (amplitude E.q η)).toMeasure) (fun _ => (1 : ℝ)) (word [x, y])
    have hi {f : Tables → ℝ} (hf : Continuous f) : Integrable f (pairLaw β s E v η) :=
      hf.integrable_of_hasCompactSupport (.of_compactSpace _)
    have i1 := hi ((continuous_word [x, y]).comp (continuous_fst (Y := Site → Bool)))
    have i2 := hi ((continuous_word [x, y]).comp (continuous_snd (X := Site → Bool)))
    have i1' : Integrable (fun p : Tables => amplitude E.q η x * amplitude E.q η y *
        word [x, y] p.1) (pairLaw β s E v η) := i1.const_mul _
    have i2' : Integrable (fun p : Tables => amplitude E.p η x * amplitude E.p η y *
        word [x, y] p.2) (pairLaw β s E v η) := i2.const_mul _
    rw [integral_const_mul, integral_add i2' i1', integral_const_mul, integral_const_mul, h1, h2]
  · exact integral_zero _ _

/-- The logarithm of the density of the angles has nonnegative mixed second
derivatives at different sites. -/
theorem curvature_nonneg (hβ : 0 ≤ β) (hs : 0 ≤ s) (E : Axes N) (v : Option (Finset Site))
    (hxy : x ≠ y) (η : SpinConfiguration N) : 0 ≤ curvature β s E v x y η := by
  let P := single β s v (amplitude E.p η)
  let Q := single β s v (amplitude E.q η)
  have ha := amplitude_nonneg E.p η
  have hb := amplitude_nonneg E.q η
  refine add_nonneg ?_ ?_
  · rw [integral_scoreSlope β s E v hxy η]
    split_ifs
    · exact mul_nonneg hβ (add_nonneg
        (mul_nonneg (mul_nonneg (ha x) (ha y)) (integral_word_nonneg hβ hs hb v _))
        (mul_nonneg (mul_nonneg (hb x) (hb y)) (integral_word_nonneg hβ hs ha v _)))
    · exact le_rfl
  · obtain ⟨X, Y, hX, hY, h1, rfl, rfl⟩ := score_split β s E v x η
    obtain ⟨X', Y', hX', hY', h2, rfl, rfl⟩ := score_split β s E v y η
    simp only [drift, h1, h2]
    rw [pairLaw, cov_split hX hY hX' hY']
    have e (c d : ℝ) (μ : ProbabilityMeasure (Site → Bool)) (F G : (Site → Bool) → ℝ) :
        ∫ ω, c * F ω * (d * G ω) ∂μ.toMeasure -
          (∫ ω, c * F ω ∂μ.toMeasure) * ∫ ω, d * G ω ∂μ.toMeasure =
        c * d * (∫ ω, F ω * G ω ∂μ.toMeasure -
          (∫ ω, F ω ∂μ.toMeasure) * ∫ ω, G ω ∂μ.toMeasure) := by
      simp only [mul_mul_mul_comm c, integral_const_mul]
      ring
    rw [e, e]
    exact add_nonneg (mul_nonneg (mul_nonneg (ha x) (ha y)) (cov_tension_nonneg hβ hs hb v x y))
      (mul_nonneg (mul_nonneg (hb x) (hb y)) (cov_tension_nonneg hβ hs ha v x y))

theorem abs_tension_le (hβ : 0 ≤ β) (hs : 0 ≤ s) {a : Site → ℝ} (ha : ∀ x, 0 ≤ a x)
    (ha1 : ∀ x, a x ≤ 1) (v : Option (Finset Site)) (x : Site) (ω : Site → Bool) :
    |tension β s v a x ω| ≤ s + 6 * β := by
  rw [tension, abs_mul, Frozen.sign_abs, one_mul]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · split_ifs
    exacts [(abs_of_nonneg hs).le, abs_zero.trans_le hs]
  · rw [abs_mul, abs_of_nonneg hβ, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ hβ
    refine (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_card_nsmul _ _ 1 fun y _ => ?_).trans ?_)
    · split_ifs
      · rw [abs_mul, Frozen.sign_abs, mul_one, abs_of_nonneg (ha y)]
        exact ha1 y
      · rw [abs_zero]
        exact zero_le_one
    · rw [nsmul_eq_mul, mul_one]
      exact_mod_cast QFTModel.ONModel3D.StatisticalMechanics.Directional.card_adjacent x

/-- The score is uniformly bounded. -/
theorem abs_score_le (hβ : 0 ≤ β) (hs : 0 ≤ s) (E : Axes N) (v : Option (Finset Site)) (x : Site)
    (η : SpinConfiguration N) (p : Tables) : |score β s E v x η p| ≤ 2 * (s + 6 * β) := by
  have h (u : SpinSpace N) (hu : ‖u‖ = 1) (a : Site → ℝ) (ha : ∀ x, 0 ≤ a x)
      (ha1 : ∀ x, a x ≤ 1) (ω : Site → Bool) :
      |amplitude u η x * tension β s v a x ω| ≤ s + 6 * β := by
    rw [abs_mul, abs_of_nonneg (amplitude_nonneg u η x)]
    exact (mul_le_mul (amplitude_le_one hu η x) (abs_tension_le hβ hs ha ha1 v x ω)
      (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  refine (abs_sub _ _).trans ((add_le_add
    (h E.p E.norm_p _ (amplitude_nonneg E.q η) (amplitude_le_one E.norm_q η) p.2)
    (h E.q E.norm_q _ (amplitude_nonneg E.p η) (amplitude_le_one E.norm_p η) p.1)).trans_eq ?_)
  ring

theorem abs_word_le_one (l : List Site) (ω : Site → Bool) : |word l ω| ≤ 1 := by
  induction l with
  | nil => simp [word]
  | cons z l ih =>
    change |sign (ω z) * word l ω| ≤ 1
    rwa [abs_mul, Frozen.sign_abs, one_mul]

/-- The mixed second derivatives are bounded by truncated two-point functions
near the two sites. -/
theorem abs_curvature_le (hβ : 0 ≤ β) (hs : 0 ≤ s) (E : Axes N) (hxy : x ≠ y)
    (η : SpinConfiguration N) : |curvature β s E none x y η| ≤
      (if y ∈ adjacent x then 2 * β else 0) + 2 * (s + 6 * β) * (2 * (s + 6 * β)) *
        ∑ u ∈ star x, ∑ w ∈ star y, pairCovariance β s E η u w := by
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [integral_scoreSlope β s E none hxy η]
    simp only [free_none, or_self, and_true]
    split_ifs
    · have h (u : SpinSpace N) (hu : ‖u‖ = 1) (μ : ProbabilityMeasure (Site → Bool)) :
          |amplitude u η x * amplitude u η y * ∫ ω, word [x, y] ω ∂μ.toMeasure| ≤ 1 := by
        rw [abs_mul, abs_mul, abs_of_nonneg (amplitude_nonneg u η x),
          abs_of_nonneg (amplitude_nonneg u η y)]
        have h1 := mul_le_mul (amplitude_le_one hu η x) (amplitude_le_one hu η y)
          (amplitude_nonneg u η y) zero_le_one
        exact (mul_le_mul (h1.trans_eq (one_mul 1)) (abs_integral_le (abs_word_le_one _))
          (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
      rw [abs_mul, abs_of_nonneg hβ, mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ hβ
      exact (abs_add_le _ _).trans ((add_le_add (h E.p E.norm_p _) (h E.q E.norm_q _)).trans_eq
        one_add_one_eq_two)
    · exact abs_zero.le
  · exact abs_pair_cov_le hβ (reads_score β s E none x η) (abs_score_le hβ hs E none x η)
      (reads_score β s E none y η) (abs_score_le hβ hs E none y η)

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Local
end
