module

public import ONModel3D.StatisticalMechanics.Stiffness.Orbit.Reading

/-! Rigidity of the conditional means for families of turns whose half energies have
Gaussian exponential means in the limit, continuity/orbit-score.md, sections 3
and 4. The slope of the first variation converges to a constant, by polarization
also for two different directions. This passes to every reading whose
conditional mean is approximated by such variations and by observables with
nearly constant slope. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Orbit

open Filter MeasureTheory ProbabilityTheory
open scoped Topology

variable {Ω ι : Type*} {m : MeasurableSpace Ω} [TopologicalSpace Ω] [CompactSpace Ω]
  [mΩ : MeasurableSpace Ω] [BorelSpace Ω] [StandardBorelSpace Ω] {ν : Measure Ω}
  [IsProbabilityMeasure ν] {l : Filter ι} {C K : ℝ} {M : ℝ → ℝ}


/-- The mean of the weight is at most one. -/
theorem IsTurn.integral_exp_le (hm : m ≤ mΩ) {T : Turn Ω} {E X Y W U : Ω → ℝ}
    (h : IsTurn m ν T E X Y W U C K M) (s : ℝ) :
    ∫ σ, Real.exp (E (T.move s σ) - E σ) ∂ν ≤ 1 := by
  have hE := h.regular.first.base
  let q := ctilt m ν T E (fun _ => 1) s
  have h1 : ∫ σ, Real.exp (E (T.move s σ) - E σ) ∂ν = ∫ ω, q ω ∂ν := by
    have hc : Continuous fun σ => Real.exp (E (T.move s σ) - E σ) :=
      ((hE.comp (T.continuous_right s)).sub hE).rexp
    rw [← integral_cond hm hc]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    simp only [q, ctilt, Turn.tilt, one_mul]
    rfl
  obtain ⟨b, -, hb⟩ := exists_bound_ctilt (m := m) (ν := ν) (T := T) (F := fun _ => 1)
    continuous_const hE s
  have hqm : Measurable q := (measurable_ctilt (m := m) (ν := ν) (T := T) (F := fun _ => 1)
    continuous_const hE s).mono hm le_rfl
  have i1 : Integrable q ν := integrable_bounded hqm hb
  have i2 : Integrable (fun ω => q ω ^ 2) ν :=
    integrable_bounded (c := b ^ 2) (hqm.pow_const 2) fun ω => by
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hb ω) 2
  have h2 : ∫ ω, q ω ^ 2 ∂ν = 1 := by
    simpa using h.balanced.integral_sq s (F := fun _ => 1) measurable_const ⟨1, by simp⟩
  have h3 : ∫ ω, q ω ∂ν ≤ ∫ ω, (1 / 2 + q ω ^ 2 / 2) ∂ν := by
    refine integral_mono i1 ((integrable_const _).add (i2.div_const 2)) fun ω => ?_
    change q ω ≤ 1 / 2 + q ω ^ 2 / 2
    nlinarith [sq_nonneg (q ω - 1)]
  rw [integral_add (integrable_const _) (i2.div_const 2), integral_const, probReal_univ, one_smul,
    integral_div, h2] at h3
  rw [h1]
  linarith

/-- The conditional dispersion of the first variation of a half energy converges
to minus twice the coefficient of its Gaussian exponential mean. -/
theorem inProb_dispersion [NeBot l] (hm : m ≤ mΩ) {T : ι → Turn Ω} {E X Y W U : ι → Ω → ℝ} {a : ℝ}
    (h : ∀ᶠ i in l, IsTurn m ν (T i) (E i) (X i) (Y i) (W i) (U i) C K M)
    (hl : ∀ s, Tendsto (fun i => ∫ σ, Real.exp (E i ((T i).move s σ) - E i σ) ∂ν) l
      (𝓝 (Real.exp (-(a * s ^ 2) / 2)))) :
    InProb ν l (fun i => dispersion m ν (X i) (Y i)) (-(2 * a)) := by
  have ha : 0 ≤ a := by
    have h1 : Real.exp (-(a * 1 ^ 2) / 2) ≤ 1 :=
      le_of_tendsto (hl 1) (h.mono fun i hi => hi.integral_exp_le hm 1)
    rw [Real.exp_le_one_iff] at h1
    linarith
  let S := {i | IsTurn m ν (T i) (E i) (X i) (Y i) (W i) (U i) C K M}
  have hr : Set.range (Subtype.val : S → ι) ∈ l := by rwa [Subtype.range_val]
  have h1 := tendsto_dispersion (ι := S) (l := comap Subtype.val l) (T := fun i => T i)
    (E := fun i => E i) (X := fun i => X i) (Y := fun i => Y i) (W := fun i => W i) hm
    (fun i => i.2.measurable_move) (fun i => i.2.regular) (fun i => i.2.moment)
    (fun i => i.2.balanced) ha fun s => (hl s).comp tendsto_comap
  have h2 := (tendsto_comap'_iff (m := fun i => ∫ ω, min 1 |dispersion m ν (X i) (Y i) ω + 2 * a| ∂ν)
    (g := 𝓝 0) hr).mp h1
  simpa only [InProb, sub_neg_eq_add] using h2

/-- Polarization of the conditional dispersion. -/
theorem dispersion_add {X X' Y Y' Z : Ω → ℝ} (hX : Continuous X) (hX' : Continuous X')
    (hY : Continuous Y) (hY' : Continuous Y') (hZ : Continuous Z) (ω : Ω) :
    dispersion m ν (fun σ => X σ + X' σ) (fun σ => Y σ + 2 * Z σ + Y' σ) ω =
      dispersion m ν X Y ω + dispersion m ν X' Y' ω + 2 * condSlope m ν X X' Z ω := by
  have h1 : cond m ν (fun σ => Y σ + 2 * Z σ + Y' σ + (X σ + X' σ) * (X σ + X' σ)) ω =
      cond m ν (fun σ => Y σ + X σ * X σ) ω + cond m ν (fun σ => Y' σ + X' σ * X' σ) ω +
        2 * cond m ν (fun σ => Z σ + X' σ * X σ) ω := by
    have i1 : Continuous fun σ => Y σ + X σ * X σ := by fun_prop
    have i2 : Continuous fun σ => Y' σ + X' σ * X' σ := by fun_prop
    have i3 : Continuous fun σ => 2 * (Z σ + X' σ * X σ) := by fun_prop
    rw [← cond_const_mul, ← cond_add i1 i2, ← cond_add (D := fun σ => Y σ + X σ * X σ +
      (Y' σ + X' σ * X' σ)) (i1.add i2) i3]
    congr 1
    funext σ
    ring
  rw [dispersion, dispersion, dispersion, condSlope, h1, cond_add hX hX']
  ring

/-- The slope of the first variation in a second direction. -/
theorem inProb_mixed {X X' Y Y' Z : ι → Ω → ℝ} {a b c : ℝ} (hm : m ≤ mΩ)
    (hX : ∀ i, Continuous (X i)) (hX' : ∀ i, Continuous (X' i)) (hY : ∀ i, Continuous (Y i))
    (hY' : ∀ i, Continuous (Y' i)) (hZ : ∀ i, Continuous (Z i))
    (h1 : InProb ν l (fun i => dispersion m ν (X i) (Y i)) a)
    (h2 : InProb ν l (fun i => dispersion m ν (X' i) (Y' i)) b)
    (h3 : InProb ν l (fun i => dispersion m ν (fun σ => X i σ + X' i σ)
      (fun σ => Y i σ + 2 * Z i σ + Y' i σ)) c) :
    InProb ν l (fun i => condSlope m ν (X i) (X' i) (Z i)) ((c - a - b) / 2) := by
  have meas {A B : Ω → ℝ} (hA : Continuous A) (hB : Continuous B) :
      Measurable (dispersion m ν A B) := by
    rw [← condSlope_self]
    exact measurable_condSlope hm hA hA hB
  have m1 (i : ι) := meas (hX i) (hY i)
  have m2 (i : ι) := meas (hX' i) (hY' i)
  have m3 (i : ι) := meas ((hX i).add (hX' i)) (((hY i).add ((hZ i).const_mul 2)).add (hY' i))
  have h4 := ((h3.add (h1.const_mul m1 (-1)) m3 fun i => (m1 i).const_mul _).add
    (h2.const_mul m2 (-1)) (fun i => (m3 i).add ((m1 i).const_mul _))
      fun i => (m2 i).const_mul _).const_mul (fun i => ((m3 i).add ((m1 i).const_mul _)).add
        ((m2 i).const_mul _)) (1 / 2)
  convert h4 using 1
  · funext i ω
    rw [dispersion_add (hX i) (hX' i) (hY i) (hY' i) (hZ i)]
    ring
  · ring

/-- A reading whose conditional mean is approximated in mean by readings with
convergent slopes and by observables with nearly constant slopes. The slope of
its conditional mean converges to the limit of the means. -/
theorem inProb_condSlope [NeBot l] (hm : m ≤ mΩ) {T : ι → Turn Ω}
    {E X Y W U D D₁ D₂ : ι → Ω → ℝ} {c : ℝ}
    (h : ∀ᶠ i in l, IsTurn m ν (T i) (E i) (X i) (Y i) (W i) (U i) C K M)
    (hX : ∀ i, Continuous (X i)) (hDc : ∀ i, Continuous (D i)) (hD₁c : ∀ i, Continuous (D₁ i))
    (hD : ∀ᶠ i in l, IsReading m ν (T i) (E i) (D i) (D₁ i) (D₂ i) K)
    (hD4 : ∀ᶠ i in l, ∫ σ, D i σ ^ 4 ∂ν ≤ K)
    (hc : Tendsto (fun i => ∫ ω, condSlope m ν (X i) (D i) (D₁ i) ω ∂ν) l (𝓝 c))
    (happ : ∀ δ : ℝ, 0 < δ → ∃ (V V₁ V₂ G G₁ G₂ : ι → Ω → ℝ) (d r : ℝ), (∀ i, Continuous (V i)) ∧
      (∀ i, Continuous (V₁ i)) ∧ (∀ᶠ i in l, IsReading m ν (T i) (E i) (V i) (V₁ i) (V₂ i) K) ∧
      InProb ν l (fun i => condSlope m ν (X i) (V i) (V₁ i)) d ∧
      (∀ᶠ i in l, (T i).HasSlope (G i) (G₁ i) ∧ (T i).HasSlope (G₁ i) (G₂ i) ∧
        ∀ σ, |G₂ i σ| ≤ K) ∧ |r| ≤ K ∧ InProb ν l G₁ r ∧
      ∀ᶠ i in l, ∫ ω, |cond m ν (fun σ => D i σ + (-1) * V i σ) ω - G i ω| ∂ν ≤ δ) :
    InProb ν l (fun i => condSlope m ν (X i) (D i) (D₁ i)) c := by
  obtain ⟨ω₀⟩ := nonempty_of_isProbabilityMeasure ν
  have hK : 0 ≤ K := by
    obtain ⟨i, hi⟩ := hD.exists
    exact (abs_nonneg _).trans (hi.smooth.bound_first ω₀)
  have hmeas (i : ι) := measurable_condSlope (m := m) (ν := ν) hm (hX i) (hDc i) (hD₁c i)
  refine inProb_of_approx hmeas (B := slopeMoment K 0 1 (K + M 4)) (fun i c => ?_) ?_ hc
    fun ε hε => ?_
  · obtain ⟨b, hb⟩ := (exists_bound (hD₁c i)).imp fun b hb => hb.2
    simpa using (condSlope_moment (m := m) (ν := ν) (c := c) hm (hX i) (hDc i) hb (hD₁c i) 1 le_rfl).1
  · filter_upwards [h, hD, hD4] with i h1 h2 h3
    have h4 := (condSlope_moment (m := m) (ν := ν) (c := 0) (J := K + M 4) hm (hX i) (hDc i) h2.smooth.bound_first
      (hD₁c i) 1 ?_).2
    · simpa using h4
    · have i1 : Integrable (fun σ => D i σ ^ 4) ν :=
        Turn.integrable_continuous ((hDc i).pow 4)
      have i2 : Integrable (fun σ => X i σ ^ 4) ν := Turn.integrable_continuous ((hX i).pow 4)
      have i3 : Integrable (fun σ => Real.exp (4 * |X i σ|)) ν :=
        Turn.integrable_continuous (continuous_const.mul (hX i).abs).rexp
      simp only [mul_one]
      rw [integral_add i1 i2]
      refine add_le_add h3 ((integral_mono i2 i3 fun σ => ?_).trans (h1.moment 4 (by norm_num)))
      have h5 : Real.exp (4 * |X i σ|) = Real.exp |X i σ| ^ 4 := by
        rw [← Real.exp_natCast_mul]
        norm_num
      change X i σ ^ 4 ≤ Real.exp (4 * |X i σ|)
      rw [h5, ← Even.pow_abs (show Even 4 by decide)]
      exact pow_le_pow_left₀ (abs_nonneg _) (IsRegular.abs_le_exp _) 4
  let L := (2 + |(-1 : ℝ)| + 2 * (-1) ^ 2) * (K + K)
  have hKL : K ≤ L := by
    simp only [L]
    norm_num
    linarith
  obtain ⟨δ, hδ, near⟩ := exists_near (m := m) (ν := ν) C L M hε
  obtain ⟨V, V₁, V₂, G, G₁, G₂, d, r, hV, hV₁, hVr, hVd, hG, hr, hGr, hle⟩ := happ δ hδ
  refine ⟨fun i ω => condSlope m ν (X i) (V i) (V₁ i) ω + r, d + r,
    fun i => (measurable_condSlope hm (hX i) (hV i) (hV₁ i)).add_const r, ?_, ?_⟩
  · simpa only [InProb, add_sub_add_right_eq_sub] using hVd
  · filter_upwards [h, hD, hVr, hG, hle, hGr.eventually (eventually_le_nhds hδ)]
      with i h1 h2 h3 h4 h5 h6
    have h7 := h2.add_mul hm h1.measurable_move h1.regular.first.base h3 (-1)
    have h8 : IsTurn m ν (T i) (E i) (X i) (Y i) (W i) (U i) C L M :=
      { h1 with inverse := fun t ht => (h1.inverse t ht).trans hKL }
    have h9 := near hm h8 h7.smooth h7.second h7.balanced h4.1 h4.2.1
      (fun σ => (h4.2.2 σ).trans hKL) (hr.trans hKL) h5 h6
    refine le_trans (le_of_eq ?_) h9
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    simp only
    rw [condSlope_add (V := fun σ => -1 * V i σ) (V₁ := fun σ => -1 * V₁ i σ) (hX i) (hDc i)
      (hD₁c i) (continuous_const.mul (hV i)) (continuous_const.mul (hV₁ i)), condSlope_const_mul]
    congr 2
    ring

/-- Convergence in every finite order. -/
theorem InProb.condSlope_pow (hm : m ≤ mΩ) {X D D₁ : ι → Ω → ℝ} {c : ℝ}
    (h : InProb ν l (fun i => condSlope m ν (X i) (D i) (D₁ i)) c)
    (hX : ∀ i, Continuous (X i)) (hD : ∀ i, Continuous (D i)) (hD₁ : ∀ i, Continuous (D₁ i))
    (hb : ∀ᶠ i in l, ∀ σ, |D₁ i σ| ≤ K) {p : ℕ} (hp : p ≠ 0) {J : ℝ}
    (hJ : ∀ᶠ i in l, ∫ σ, (D i σ ^ (4 * p) + X i σ ^ (4 * p)) ∂ν ≤ J) :
    Tendsto (fun i => ∫ ω, |condSlope m ν (X i) (D i) (D₁ i) ω - c| ^ p ∂ν) l (𝓝 0) := by
  refine h.tendsto_pow (fun i => measurable_condSlope hm (hX i) (hD i) (hD₁ i)) hp
    (B := slopeMoment K c p J) (fun i => ?_) ?_
  · obtain ⟨b, hb⟩ := (exists_bound (hD₁ i)).imp fun b hb => hb.2
    exact (condSlope_moment hm (hX i) (hD i) hb (hD₁ i) p le_rfl).1
  · filter_upwards [hb, hJ] with i h1 h2
    exact (condSlope_moment hm (hX i) (hD i) h1 (hD₁ i) p h2).2

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Orbit
end
