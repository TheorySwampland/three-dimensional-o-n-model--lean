module

public import ONModel3D.StatisticalMechanics.Stiffness.Orbit.Probability

/-! Readings on one side of the plane, for which the conditional mean is carried by
the turns. The slope of the conditional mean is linear in the reading and has
moments of all orders, continuity/orbit-score.md, section 4. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Orbit

open Filter MeasureTheory ProbabilityTheory
open scoped Topology

variable {Ω : Type*} {m : MeasurableSpace Ω} [TopologicalSpace Ω] [CompactSpace Ω]
  [mΩ : MeasurableSpace Ω] [BorelSpace Ω] [StandardBorelSpace Ω] {ν : Measure Ω}
  [IsProbabilityMeasure ν] {T : Turn Ω} {E X Y W U D D₁ D₂ V V₁ V₂ : Ω → ℝ} {C K L a c : ℝ}
  {M : ℝ → ℝ}


theorem cond_add (hD : Continuous D) (hV : Continuous V) (ω : Ω) :
    cond m ν (fun σ => D σ + V σ) ω = cond m ν D ω + cond m ν V ω :=
  integral_add (Turn.integrable_continuous hD) (Turn.integrable_continuous hV)

omit [TopologicalSpace Ω] [CompactSpace Ω] [BorelSpace Ω] in
theorem cond_const_mul (a : ℝ) (D : Ω → ℝ) (ω : Ω) :
    cond m ν (fun σ => a * D σ) ω = a * cond m ν D ω := integral_const_mul a D

theorem condSlope_add (hX : Continuous X) (hD : Continuous D) (hD₁ : Continuous D₁)
    (hV : Continuous V) (hV₁ : Continuous V₁) (ω : Ω) :
    condSlope m ν X (fun σ => D σ + V σ) (fun σ => D₁ σ + V₁ σ) ω =
      condSlope m ν X D D₁ ω + condSlope m ν X V V₁ ω := by
  have h : cond m ν (fun σ => D₁ σ + V₁ σ + (D σ + V σ) * X σ) ω =
      cond m ν (fun σ => D₁ σ + D σ * X σ) ω + cond m ν (fun σ => V₁ σ + V σ * X σ) ω := by
    rw [← cond_add (D := fun σ => D₁ σ + D σ * X σ) (V := fun σ => V₁ σ + V σ * X σ)
      (hD₁.add (hD.mul hX)) (hV₁.add (hV.mul hX))]
    congr 1
    funext σ
    ring
  rw [condSlope, condSlope, condSlope, h, cond_add hD hV]
  ring

omit [TopologicalSpace Ω] [CompactSpace Ω] [BorelSpace Ω] in
theorem condSlope_const_mul (a : ℝ) (ω : Ω) :
    condSlope m ν X (fun σ => a * D σ) (fun σ => a * D₁ σ) ω = a * condSlope m ν X D D₁ ω := by
  have h : cond m ν (fun σ => a * D₁ σ + a * D σ * X σ) ω =
      a * cond m ν (fun σ => D₁ σ + D σ * X σ) ω := by
    rw [← cond_const_mul]
    congr 1
    funext σ
    ring
  rw [condSlope, condSlope, h, cond_const_mul]
  ring

/-- An observable with bounded slopes, a bounded second moment and a balanced pairing. -/
structure IsReading (m : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω]
    (ν : Measure Ω) [IsProbabilityMeasure ν] (T : Turn Ω) (E D D₁ D₂ : Ω → ℝ) (K : ℝ) : Prop where
  smooth : IsSmooth T D D₁ D₂ K
  second : ∫ σ, D σ ^ 2 ∂ν ≤ K
  balanced : IsBalanced m ν T E D

theorem IsBalanced.add (hE : Continuous E) (h : IsBalanced m ν T E D) (h' : IsBalanced m ν T E V)
    (hm : m ≤ mΩ) (hT : ∀ t, Measurable[m, m] (T.move t)) (hD : Continuous D) (hV : Continuous V) :
    IsBalanced m ν T E fun σ => D σ + V σ := by
  intro t F hF hb
  have hq := bounded_ctilt (m := m) (ν := ν) (T := T) (F := fun _ => 1) continuous_const hE t
  have i1 {A : Ω → ℝ} (hA : Continuous A) : Integrable (fun ω => F (T.move t ω) *
      (ctilt m ν T E A t ω * ctilt m ν T E (fun _ => 1) t ω)) ν := by
    obtain ⟨c, hc⟩ := bounded_mul (hb.imp fun c hc σ => hc (T.move t σ))
      (bounded_mul (bounded_ctilt (m := m) (ν := ν) (T := T) hA hE t) hq)
    exact integrable_bounded (((hF.comp (hT t)).mul ((measurable_ctilt hA hE t).mul
      (measurable_ctilt continuous_const hE t))).mono hm le_rfl) hc
  have i2 {A : Ω → ℝ} (hA : Continuous A) : Integrable (fun ω => F ω * A ω) ν := by
    obtain ⟨c, hc⟩ := bounded_mul hb ((exists_bound hA).imp fun c h => h.2)
    exact integrable_bounded ((hF.mono hm le_rfl).mul hA.measurable) hc
  have h1 (ω : Ω) : ctilt m ν T E (fun σ => D σ + V σ) t ω =
      ctilt m ν T E D t ω + ctilt m ν T E V t ω := by
    simp only [ctilt, Turn.tilt, add_mul]
    exact integral_add (Turn.integrable_tilt hD hE t) (Turn.integrable_tilt hV hE t)
  simp only [h1, add_mul, mul_add]
  rw [integral_add (i1 hD) (i1 hV), integral_add (i2 hD) (i2 hV), h t F hF hb, h' t F hF hb]

omit [CompactSpace Ω] [BorelSpace Ω] in
theorem IsBalanced.const_mul (h : IsBalanced m ν T E D) (a : ℝ) :
    IsBalanced m ν T E fun σ => a * D σ := by
  intro t F hF hb
  have h1 (ω : Ω) : ctilt m ν T E (fun σ => a * D σ) t ω = a * ctilt m ν T E D t ω := by
    simp only [ctilt, Turn.tilt, mul_assoc]
    exact integral_const_mul _ _
  have h2 := congrArg (a * ·) (h t F hF hb)
  simp only [← integral_const_mul] at h2
  refine Eq.trans (integral_congr_ae (ae_of_all _ fun ω => ?_)) (h2.trans
    (integral_congr_ae (ae_of_all _ fun ω => ?_)))
  · simp only [h1]
    ring
  · simp only
    ring

omit [CompactSpace Ω] [BorelSpace Ω] in
theorem IsReading.mono (h : IsReading m ν T E D D₁ D₂ K) (hK : K ≤ L) :
    IsReading m ν T E D D₁ D₂ L :=
  ⟨⟨h.smooth.first, h.smooth.second, fun σ => (h.smooth.bound_first σ).trans hK,
    fun σ => (h.smooth.bound_second σ).trans hK⟩, h.second.trans hK, h.balanced⟩

/-- Linear combinations of two readings. -/
theorem IsReading.add_mul (hm : m ≤ mΩ) (hT : ∀ t, Measurable[m, m] (T.move t))
    (hE : Continuous E) (h : IsReading m ν T E D D₁ D₂ K) (h' : IsReading m ν T E V V₁ V₂ L)
    (a : ℝ) : IsReading m ν T E (fun σ => D σ + a * V σ) (fun σ => D₁ σ + a * V₁ σ)
      (fun σ => D₂ σ + a * V₂ σ) ((2 + |a| + 2 * a ^ 2) * (K + L)) := by
  obtain ⟨ω⟩ := nonempty_of_isProbabilityMeasure ν
  have hK : 0 ≤ K := (abs_nonneg _).trans (h.smooth.bound_first ω)
  have hL : 0 ≤ L := (abs_nonneg _).trans (h'.smooth.bound_first ω)
  have ha := abs_nonneg a
  have hD := h.smooth.first.base
  have hV := h'.smooth.first.base
  have hc : K + |a| * L ≤ (2 + |a| + 2 * a ^ 2) * (K + L) := by
    nlinarith [mul_nonneg ha hK, mul_nonneg (sq_nonneg a) (add_nonneg hK hL)]
  have hb {A B : Ω → ℝ} (hA : ∀ σ, |A σ| ≤ K) (hB : ∀ σ, |B σ| ≤ L) (σ : Ω) :
      |A σ + a * B σ| ≤ (2 + |a| + 2 * a ^ 2) * (K + L) := by
    refine ((abs_add_le _ _).trans (add_le_add (hA σ) ?_)).trans hc
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hB σ) ha
  refine ⟨⟨h.smooth.first.add (h'.smooth.first.const_mul a),
    h.smooth.second.add (h'.smooth.second.const_mul a),
    hb h.smooth.bound_first h'.smooth.bound_first,
    hb h.smooth.bound_second h'.smooth.bound_second⟩, ?_,
    h.balanced.add hE (h'.balanced.const_mul a) hm hT hD (continuous_const.mul hV)⟩
  have i1 : Integrable (fun σ => D σ ^ 2) ν := Turn.integrable_continuous (by fun_prop)
  have i2 : Integrable (fun σ => V σ ^ 2) ν := Turn.integrable_continuous (by fun_prop)
  have h1 : ∫ σ, (D σ + a * V σ) ^ 2 ∂ν ≤ ∫ σ, (2 * D σ ^ 2 + 2 * a ^ 2 * V σ ^ 2) ∂ν := by
    refine integral_mono (Turn.integrable_continuous (by fun_prop))
      ((i1.const_mul 2).add (i2.const_mul (2 * a ^ 2))) fun σ => ?_
    simp only
    nlinarith [sq_nonneg (D σ - a * V σ)]
  rw [integral_add (i1.const_mul 2) (i2.const_mul _), integral_const_mul, integral_const_mul] at h1
  have h2 := mul_le_mul_of_nonneg_left h'.second (show 0 ≤ 2 * a ^ 2 by positivity)
  refine h1.trans ?_
  nlinarith [h.second, mul_nonneg ha (add_nonneg hK hL), mul_nonneg (sq_nonneg a) hK]

/-- Pointwise bound of the slope by one conditional mean. -/
theorem abs_condSlope_sub_le (hX : Continuous X) (hD : Continuous D) (hD₁ : ∀ σ, |D₁ σ| ≤ K)
    (hD₁c : Continuous D₁) (ω : Ω) :
    |condSlope m ν X D D₁ ω - c| ≤ cond m ν (fun σ => (K + |c|) + (D σ ^ 2 + X σ ^ 2)) ω := by
  let μ := condExpKernel ν m ω
  have iD : Integrable (fun σ => D σ ^ 2) μ := Turn.integrable_continuous (by fun_prop)
  have iX : Integrable (fun σ => X σ ^ 2) μ := Turn.integrable_continuous (by fun_prop)
  have i1 : Integrable (fun σ => D₁ σ) μ := Turn.integrable_continuous hD₁c
  have i2 : Integrable (fun σ => D σ * X σ) μ := Turn.integrable_continuous (hD.mul hX)
  have e1 : cond m ν (fun σ => D₁ σ + D σ * X σ) ω = cond m ν D₁ ω + ∫ σ, D σ * X σ ∂μ :=
    integral_add i1 i2
  have e2 : cond m ν (fun σ => (K + |c|) + (D σ ^ 2 + X σ ^ 2)) ω =
      (K + |c|) + (∫ σ, D σ ^ 2 ∂μ + ∫ σ, X σ ^ 2 ∂μ) := by
    change ∫ σ, ((K + |c|) + (D σ ^ 2 + X σ ^ 2)) ∂μ = _
    have iDX : Integrable (fun σ => D σ ^ 2 + X σ ^ 2) μ := iD.add iX
    rw [integral_add (integrable_const _) iDX, integral_add iD iX]
    simp
  have b1 := abs_cond_le (m := m) (ν := ν) hD₁ ω
  have b2 : |∫ σ, D σ * X σ ∂μ| ≤ (∫ σ, D σ ^ 2 ∂μ + ∫ σ, X σ ^ 2 ∂μ) / 2 := by
    rw [← integral_add iD iX, ← integral_div]
    refine abs_integral_le_integral_abs.trans (integral_mono i2.abs ((iD.add iX).div_const 2)
      fun σ => ?_)
    simp only
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (D σ + X σ), sq_nonneg (D σ - X σ)]
  have b3 : |cond m ν D ω * cond m ν X ω| ≤ (∫ σ, D σ ^ 2 ∂μ + ∫ σ, X σ ^ 2 ∂μ) / 2 := by
    have j1 : cond m ν D ω ^ 2 ≤ ∫ σ, D σ ^ 2 ∂μ :=
      IsRegular.integral_pow_le even_two (Turn.integrable_continuous hD) iD
    have j2 : cond m ν X ω ^ 2 ≤ ∫ σ, X σ ^ 2 ∂μ :=
      IsRegular.integral_pow_le even_two (Turn.integrable_continuous hX) iX
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (cond m ν D ω + cond m ν X ω),
      sq_nonneg (cond m ν D ω - cond m ν X ω)]
  rw [e2, condSlope, e1]
  have b4 := abs_sub (cond m ν D₁ ω + ∫ σ, D σ * X σ ∂μ - cond m ν D ω * cond m ν X ω) c
  have b5 := abs_sub (cond m ν D₁ ω + ∫ σ, D σ * X σ ∂μ) (cond m ν D ω * cond m ν X ω)
  have b6 := abs_add_le (cond m ν D₁ ω) (∫ σ, D σ * X σ ∂μ)
  linarith

/-- The constant in the moments of a slope. -/
def slopeMoment (K c : ℝ) (p : ℕ) (J : ℝ) : ℝ :=
  2 ^ (2 * p) * ((K + |c|) ^ (2 * p) + 2 ^ (2 * p) * J)

/-- Moments of the slope from moments of the reading and the first variation. -/
theorem condSlope_moment (hm : m ≤ mΩ) (hX : Continuous X) (hD : Continuous D)
    (hD₁ : ∀ σ, |D₁ σ| ≤ K) (hD₁c : Continuous D₁) (p : ℕ) {J : ℝ}
    (hJ : ∫ σ, (D σ ^ (4 * p) + X σ ^ (4 * p)) ∂ν ≤ J) :
    Integrable (fun ω => (|condSlope m ν X D D₁ ω - c| ^ p) ^ 2) ν ∧
      ∫ ω, (|condSlope m ν X D D₁ ω - c| ^ p) ^ 2 ∂ν ≤ slopeMoment K c p J := by
  let Q (σ : Ω) : ℝ := (K + |c|) + (D σ ^ 2 + X σ ^ 2)
  have hQ : Continuous Q := by fun_prop
  have hK (ω : Ω) : 0 ≤ K + |c| := add_nonneg ((abs_nonneg _).trans (hD₁ ω)) (abs_nonneg c)
  have h1 (ω : Ω) : (|condSlope m ν X D D₁ ω - c| ^ p) ^ 2 ≤ cond m ν (fun σ => Q σ ^ (2 * p)) ω := by
    rw [← pow_mul, mul_comm p 2]
    refine (pow_le_pow_left₀ (abs_nonneg _) (abs_condSlope_sub_le hX hD hD₁ hD₁c ω) _).trans ?_
    exact IsRegular.integral_pow_le (even_two_mul p) (Turn.integrable_continuous hQ)
      (Turn.integrable_continuous (hQ.pow _))
  have h2 (σ : Ω) : Q σ ^ (2 * p) ≤ 2 ^ (2 * p) * ((K + |c|) ^ (2 * p) +
      2 ^ (2 * p) * (D σ ^ (4 * p) + X σ ^ (4 * p))) := by
    have two (n : ℕ) : (2:ℝ) ^ (n - 1) ≤ 2 ^ n := pow_le_pow_right₀ one_le_two (Nat.sub_le n 1)
    have s1 := add_pow_le (hK σ) (add_nonneg (sq_nonneg (D σ)) (sq_nonneg (X σ))) (2 * p)
    have s2 := add_pow_le (sq_nonneg (D σ)) (sq_nonneg (X σ)) (2 * p)
    simp only [← pow_mul, show 2 * (2 * p) = 4 * p by ring] at s2
    have n1 : 0 ≤ D σ ^ (4 * p) := (Even.mul_right (by decide) p).pow_nonneg _
    have n2 : 0 ≤ X σ ^ (4 * p) := (Even.mul_right (by decide) p).pow_nonneg _
    have n3 : 0 ≤ (K + |c|) ^ (2 * p) := pow_nonneg (hK σ) _
    have s3 : (D σ ^ 2 + X σ ^ 2) ^ (2 * p) ≤ 2 ^ (2 * p) * (D σ ^ (4 * p) + X σ ^ (4 * p)) :=
      s2.trans (mul_le_mul_of_nonneg_right (two _) (add_nonneg n1 n2))
    have n4 : 0 ≤ (D σ ^ 2 + X σ ^ 2) ^ (2 * p) := by positivity
    refine s1.trans ((mul_le_mul_of_nonneg_right (two _) (add_nonneg n3 n4)).trans ?_)
    gcongr
  have hc := integrable_cond (m := m) (ν := ν) hm (hQ.pow (2 * p))
  have hS := (measurable_condSlope (m := m) (ν := ν) hm hX hD hD₁c)
  have hi : Integrable (fun ω => (|condSlope m ν X D D₁ ω - c| ^ p) ^ 2) ν :=
    hc.mono' (((continuous_abs.measurable.comp (hS.sub_const c)).pow_const p).pow_const
      2).aestronglyMeasurable (ae_of_all _ fun ω => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact h1 ω)
  refine ⟨hi, (integral_mono hi hc h1).trans ?_⟩
  rw [integral_cond hm (hQ.pow _)]
  have i1 : Integrable (fun σ => D σ ^ (4 * p) + X σ ^ (4 * p)) ν :=
    Turn.integrable_continuous (by fun_prop)
  refine (integral_mono (Turn.integrable_continuous (hQ.pow _)) (((integrable_const _).add
    (i1.const_mul _)).const_mul _) h2).trans ?_
  rw [integral_const_mul, integral_add' (integrable_const _) (i1.const_mul _), integral_const_mul]
  simp only [integral_const, probReal_univ, one_smul]
  rw [slopeMoment]
  gcongr

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Orbit
end
