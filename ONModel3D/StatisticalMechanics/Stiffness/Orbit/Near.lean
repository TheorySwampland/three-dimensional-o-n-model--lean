module

public import ONModel3D.StatisticalMechanics.Stiffness.Orbit.Slope

/-! If the conditional mean of an observable is close to a second observable whose
slope is nearly constant, then its own slope is nearly the same constant, with
an error that depends only on uniform moments, continuity/orbit-score.md,
section 4, (11). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Orbit

open Filter MeasureTheory ProbabilityTheory Set

variable {Ω : Type*} {m : MeasurableSpace Ω} [TopologicalSpace Ω] [CompactSpace Ω]
  [mΩ : MeasurableSpace Ω] [BorelSpace Ω] [StandardBorelSpace Ω] {ν : Measure Ω}
  [IsProbabilityMeasure ν] {T : Turn Ω} {E X Y W U D D₁ D₂ G G₁ G₂ : Ω → ℝ} {C K r : ℝ}
  {M : ℝ → ℝ}


/-- A one-parameter group with a regular half energy `E` for the conditional
weights and a total energy `U` for the full law, with uniform moments. -/
structure IsTurn (m : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω]
    (ν : Measure Ω) [IsProbabilityMeasure ν] (T : Turn Ω) (E X Y W U : Ω → ℝ) (C K : ℝ)
    (M : ℝ → ℝ) : Prop where
  measurable_move : ∀ t, Measurable[m, m] (T.move t)
  regular : IsRegular T E X Y W C
  moment : ∀ r, 0 ≤ r → ∫ σ, Real.exp (r * |X σ|) ∂ν ≤ M r
  balanced : IsBalanced m ν T E fun _ => 1
  total : Continuous U
  invariant : ∀ (t : ℝ) (F : Ω → ℝ), Measurable F → (∃ c, ∀ σ, |F σ| ≤ c) →
    ∫ σ, F (T.move t σ) * Real.exp (U (T.move t σ) - U σ) ∂ν = ∫ σ, F σ ∂ν
  inverse : ∀ t, |t| ≤ 1 → ∫ σ, Real.exp (-(U (T.move t σ) - U σ)) ∂ν ≤ K

theorem min_one_add_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : min 1 (x + y) ≤ min 1 x + min 1 y := by
  rcases le_total 1 x with h | h
  · rw [min_eq_left h]
    exact (min_le_left _ _).trans (le_add_of_nonneg_right (le_min zero_le_one hy))
  rcases le_total 1 y with h' | h'
  · rw [min_eq_left h']
    exact (min_le_left _ _).trans (le_add_of_nonneg_left (le_min zero_le_one hx))
  · rw [min_eq_right h, min_eq_right h']
    exact min_le_right _ _

theorem one_le_sq_div {q R : ℝ} (hR : 1 ≤ R) (hq : R ≤ q) : 1 ≤ q ^ 2 / R := by
  rw [one_le_div (by linarith)]
  nlinarith

/-- Truncation of a factor at height `R`. -/
theorem min_one_mul_le {q x R : ℝ} (hR : 1 ≤ R) (hx : 0 ≤ x) : min 1 (q * x) ≤ R * x + q ^ 2 / R := by
  have h0 : 0 ≤ q ^ 2 / R := by positivity
  rcases le_total q R with h | h
  · exact (min_le_right _ _).trans ((mul_le_mul_of_nonneg_right h hx).trans (le_add_of_nonneg_right h0))
  · exact (min_le_left _ _).trans ((one_le_sq_div hR h).trans (le_add_of_nonneg_left (by positivity)))

theorem min_one_mul_min_le {q x R : ℝ} (hR : 1 ≤ R) (hx : 0 ≤ x) :
    min 1 (q * x) ≤ (1 + R) * min 1 x + q ^ 2 / R := by
  have h0 : 0 ≤ q ^ 2 / R := by positivity
  rcases le_total 1 x with h | h
  · rw [min_eq_left h]
    exact (min_le_left _ _).trans (by linarith)
  · rw [min_eq_right h]
    exact (min_one_mul_le hR hx).trans (by linarith)

theorem min_one_weight_le {q x R u : ℝ} (hR : 1 ≤ R) (hx : 0 ≤ x) :
    min 1 (q * x) ≤ R ^ 2 * (x * Real.exp u) + q ^ 2 / R + Real.exp (-u) / R := by
  have h0 : 0 ≤ q ^ 2 / R := by positivity
  have h1 : 0 ≤ Real.exp (-u) / R := by positivity
  have h2 : 0 ≤ R ^ 2 * (x * Real.exp u) := by positivity
  rcases le_total (Real.exp (-u)) R with h | h
  · have h3 : x ≤ R * (x * Real.exp u) := by
      have h4 : x = Real.exp (-u) * (x * Real.exp u) := by
        rw [mul_left_comm, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
      calc x = Real.exp (-u) * (x * Real.exp u) := h4
        _ ≤ _ := by gcongr
    have h5 := min_one_mul_le (q := q) hR hx
    have h6 : R * x ≤ R ^ 2 * (x * Real.exp u) := by
      rw [sq, mul_assoc]
      gcongr
    linarith
  · have h3 : 1 ≤ Real.exp (-u) / R := (one_le_div (by linarith)).mpr h
    exact (min_le_left _ _).trans (by linarith)

omit [CompactSpace Ω] mΩ [BorelSpace Ω] [StandardBorelSpace Ω] in
theorem Turn.HasSlope.abs_linear_le (h : T.HasSlope G G₁) (h' : T.HasSlope G₁ G₂)
    (hb : ∀ σ, |G₂ σ| ≤ K) {t : ℝ} (ht : 0 ≤ t) (σ : Ω) :
    |G (T.move t σ) - G σ - t * G₁ σ| ≤ K * t ^ 2 := by
  have hK : 0 ≤ K := (abs_nonneg _).trans (hb σ)
  have h1 := fun s hs hr => abs_le_of_deriv (n := 0) (r := t) (B := K) (t := s)
    (fun s => (h'.deriv s σ).sub_const (G₁ σ)) (by simp [T.move_zero]) hK
    (fun s _ _ => by simpa using hb (T.move s σ)) hs hr
  exact abs_le_of_deriv (n := 1) (f := fun s => G (T.move s σ) - G σ - s * G₁ σ)
    (f' := fun s => G₁ (T.move s σ) - G₁ σ)
    (fun s => (((h.deriv s σ).sub_const (G σ)).sub ((hasDerivAt_id s).mul_const (G₁ σ))).congr_deriv
      (by ring)) (by simp [T.move_zero]) hK h1 ht le_rfl

/-- The bound at one fixed time and one fixed truncation. -/
theorem point_near (hm : m ≤ mΩ) (h : IsTurn m ν T E X Y W U C K M) (hD : IsSmooth T D D₁ D₂ K)
    (hb : IsBalanced m ν T E D) (hG : T.HasSlope G G₁) (hG' : T.HasSlope G₁ G₂)
    (hG₂ : ∀ σ, |G₂ σ| ≤ K) (hr : |r| ≤ K) {t R : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) (hR : 1 ≤ R) :
    ∀ᵐ ω ∂ν, t * min 1 |condSlope m ν X D D₁ ω - r| ≤
      R ^ 2 * (|cond m ν D (T.move t ω) - G (T.move t ω)| * Real.exp (U (T.move t ω) - U ω)) +
      Real.exp (-(U (T.move t ω) - U ω)) / R + R * |cond m ν D ω - G ω| +
      (1 + R) * min 1 |G₁ ω - r| + (3 / R + K * t ^ 2) * ctilt m ν T E (fun _ => 1) t ω ^ 2 +
      K * t ^ 2 + remainder m ν C K X D ω * t ^ 2 := by
  filter_upwards [h.balanced.transport hm h.measurable_move h.regular.first.base hb hD.first.base t]
    with ω hω
  have hK : 0 ≤ K := (abs_nonneg r).trans hr
  have h1 := slope_expansion (m := m) (ν := ν) h.regular hD hr ht ht1 ω
  have hq := ctilt_one_pos (m := m) (ν := ν) (T := T) h.regular.first.base t ω
  set q := ctilt m ν T E (fun _ => 1) t ω with hqdef
  have h2 : ctilt m ν T E D t ω = cond m ν D (T.move t ω) * q := by
    have h3 : ctilt m ν T E D t ω * q = cond m ν D (T.move t ω) * q * q := by rw [hω]; ring
    exact mul_right_cancel₀ hq.ne' h3
  have h4 := hG.abs_linear_le hG' hG₂ ht ω
  set S := condSlope m ν X D D₁ ω - r
  set a := cond m ν D (T.move t ω) - G (T.move t ω) with ha
  set b := cond m ν D ω - G ω with hbdef
  set g := G₁ ω - r with hg
  have hrem : 0 ≤ remainder m ν C K X D ω * t ^ 2 := by
    have h5 : 0 ≤ C := (abs_nonneg _).trans (h.regular.bound_second ω)
    have h6 : 0 ≤ cond m ν (majorant K X D) ω := integral_nonneg fun σ => by
      unfold majorant
      positivity
    unfold remainder
    positivity
  have h5 : t * |S| ≤ q * |a| + q * |b| + q * |g| + K * t ^ 2 * q +
      remainder m ν C K X D ω * t ^ 2 := by
    refine h1.trans (add_le_add ?_ le_rfl)
    have h6 : ctilt m ν T E D t ω - (cond m ν D ω + t * r) * q =
        q * (a - b + t * g + (G (T.move t ω) - G ω - t * G₁ ω)) := by
      rw [h2, ha, hbdef, hg]
      ring
    rw [h6, abs_mul, abs_of_pos hq]
    have h7 : |a - b + t * g + (G (T.move t ω) - G ω - t * G₁ ω)| ≤ |a| + |b| + |g| + K * t ^ 2 := by
      refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add (abs_sub _ _) ?_)) h4)
      rw [abs_mul, abs_of_nonneg ht]
      exact mul_le_of_le_one_left (abs_nonneg _) ht1
    refine (mul_le_mul_of_nonneg_left h7 hq.le).trans (le_of_eq ?_)
    ring
  have h8 : t * min 1 |S| ≤ min 1 (t * |S|) :=
    le_min ((mul_le_mul ht1 (min_le_left _ _) (le_min zero_le_one (abs_nonneg _))
      zero_le_one).trans (one_mul 1).le)
      (mul_le_mul_of_nonneg_left (min_le_right _ _) ht)
  have p1 : 0 ≤ q * |a| := by positivity
  have p2 : 0 ≤ q * |b| := by positivity
  have p3 : 0 ≤ q * |g| := by positivity
  have p4 : 0 ≤ K * t ^ 2 * q := by positivity
  have h9 : min 1 (t * |S|) ≤ min 1 (q * |a|) + min 1 (q * |b|) + min 1 (q * |g|) + K * t ^ 2 * q +
      remainder m ν C K X D ω * t ^ 2 := by
    refine (min_le_min_left 1 h5).trans ?_
    refine (min_one_add_le (by positivity) hrem).trans (add_le_add ?_ (min_le_right _ _))
    refine (min_one_add_le (by positivity) p4).trans (add_le_add ?_ (min_le_right _ _))
    refine (min_one_add_le (by positivity) p3).trans (add_le_add ?_ le_rfl)
    exact min_one_add_le p1 p2
  have t1 := min_one_weight_le (q := q) (u := U (T.move t ω) - U ω) hR (abs_nonneg a)
  have t2 := min_one_mul_le (q := q) hR (abs_nonneg b)
  have t3 := min_one_mul_min_le (q := q) hR (abs_nonneg g)
  have t4 : K * t ^ 2 * q ≤ K * t ^ 2 * q ^ 2 + K * t ^ 2 := by
    have h10 : q ≤ q ^ 2 + 1 := by nlinarith [sq_nonneg (q - 1)]
    calc _ ≤ K * t ^ 2 * (q ^ 2 + 1) := by gcongr
      _ = _ := by ring
  have t5 : (3 / R + K * t ^ 2) * q ^ 2 =
      q ^ 2 / R + q ^ 2 / R + q ^ 2 / R + K * t ^ 2 * q ^ 2 := by ring
  rw [t5]
  linarith

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Orbit
end
