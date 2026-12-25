module

public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Sweep.Flux
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.MeasureTheory.Function.L2Space

/-! One step of the backward elimination, moderate.md, section 四: what the coordinate `κ`
adds to a conditional mean is approximated in mean square by the readings `flux κ w w'`. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Sweep

open MeasureTheory Function Set

variable {I C : Type} [Fintype I] [Fintype C] {D : Data I C} {ρ : Table I C → ℝ}
  {floor : I → Table I C → ℝ} {F G E : Table I C → ℝ}
  [DecidableEq I] [DecidableEq C] {S : Finset (I × C)} {κ : I × C}

/-- Pairing with a reading of the coordinates in `S`. -/
theorem Density.pairing (hρ : Density D ρ floor) (hG : Integrable G D.law) (hE : Tame E)
    (rE : Reads S E) : ∫ z, G z * E z ∂D.law =
      ∫ z, marginal S (fun y => G y * ρ y) z * E z ∂base I C := by
  have h1 := hE.mul_integrable (hρ.integrable_weight.1 hG)
  rw [hρ.integral_weight]
  refine Eq.trans ?_ ((integral_marginal S h1).symm.trans ?_)
  · exact integral_congr_ae (ae_of_all _ fun z => by ring)
  · exact integral_congr_ae (ae_of_all _ fun z => by
      simp only [marginal_mul rE, mul_comm (E z)])

/-- The integration by parts, seen by the readings of `S`. -/
theorem Density.integral_expect_flux (hρ : Density D ρ floor) (hD : D.Valid)
    {w w' : Table I C → ℝ} (hw : Smooth κ w w') :
    ∫ z, 1 * expect ρ S (D.flux κ w w') z ∂D.law = 0 := by
  have := hD.probability
  have h1 := hD.tame_flux (κ := κ) hw.tame hw.tame'
  rw [hρ.pairing (integrable_const 1) (hρ.tame_expect h1 S) (reads_expect ρ S _)]
  simp only [one_mul]
  rw [integral_congr_ae (ae_cube.mono fun z hz => hρ.mul_expect hz (D.flux κ w w')),
    integral_marginal S (h1.mul hρ.tame).integrable_base, ← hρ.integral_weight]
  simp only [Data.flux, integral_neg, hD.parts κ w w' hw, neg_zero]

/-- The weak derivative for the averages with a weight orthogonal to all readings. -/
theorem Density.weak (hρ : Density D ρ floor) (hD : D.Valid) (hκ : κ ∈ S) (mG : Measurable G)
    (hG : Integrable G D.law)
    (h : ∀ w w' w'' : Table I C → ℝ, Smooth κ w w' → Smooth κ w' w'' → Reads S w → Reads S w' →
      ∫ z, G z * expect ρ S (D.flux κ w w') z ∂D.law = 0) :
    ∀ᵐ z ∂base I C, expect ρ S (D.mag κ.1) z * marginal S (fun y => G y * ρ y) z =
      -tail κ (fun z => expect ρ S (D.source κ) z * marginal S (fun y => G y * ρ y) z) z := by
  have hΓ := integrable_marginal S (hρ.integrable_weight.1 hG)
  have t1 := hρ.tame_expect (hD.tame_mag κ.1) S
  have t2 := hρ.tame_expect (hD.tame_source κ) S
  have rΓ := reads_marginal S fun y => G y * ρ y
  refine ae_eq_tail hκ (t2.measurable.mul (measurable_marginal S (mG.mul hρ.measurable)))
    (t2.mul_integrable hΓ) (t1.mul_integrable hΓ)
    (fun z z' he => by rw [reads_expect ρ S _ z z' he, rΓ z z' he])
    (fun z z' he => by rw [reads_expect ρ S _ z z' he, rΓ z z' he]) fun w w' w'' hw hw' rw rw' => ?_
  have h1 := h w w' w'' hw hw' rw rw'
  rw [hρ.pairing hG (hρ.tame_expect (hD.tame_flux hw.tame hw.tame') S) (reads_expect ρ S _),
    ← neg_eq_zero, ← integral_neg] at h1
  refine (integral_congr_ae (ae_cube.mono fun z hz => ?_)).trans h1
  have h2 : expect ρ S (D.flux κ w w') z =
      -(w' z * expect ρ S (D.mag κ.1) z + w z * expect ρ S (D.source κ) z) := by
    rw [← expect_mul rw', ← expect_mul rw, ← expect_add hρ.tame (hw.tame'.mul (hD.tame_mag _))
      (hw.tame.mul (hD.tame_source κ)) hz, ← neg_one_mul, ← expect_const_mul]
    exact congrArg (fun f => expect ρ S f z) (funext fun y => by simp only [Data.flux]; ring)
  simp only [h2]
  ring

/-- Along the coordinate `κ` an orthogonal weight is constant, up to points of density zero. -/
theorem Density.line_const (hρ : Density D ρ floor) (hD : D.Valid) (G : Table I C → ℝ)
    {z : Table I C} (hz : Cube z)
    (f1 : ∀ᵐ y ∂uniform, expect ρ (insert κ S) (D.mag κ.1) (update z κ y) *
      marginal (insert κ S) (fun y => G y * ρ y) (update z κ y) = -tail κ (fun z =>
        expect ρ (insert κ S) (D.source κ) z * marginal (insert κ S) (fun y => G y * ρ y) z)
          (update z κ y))
    (f2 : ∀ᵐ y ∂uniform, expect ρ (insert κ S) (D.mag κ.1) (update z κ y) *
      marginal (insert κ S) ρ (update z κ y) = -tail κ (fun z =>
        expect ρ (insert κ S) (D.source κ) z * marginal (insert κ S) ρ z) (update z κ y))
    (f3 : Integrable (fun y => expect ρ (insert κ S) (D.source κ) (update z κ y) *
      marginal (insert κ S) (fun y => G y * ρ y) (update z κ y)) uniform) :
    ∃ g, ∀ᵐ y ∂uniform, marginal (insert κ S) (fun y => G y * ρ y) (update z κ y) =
      g * marginal (insert κ S) ρ (update z κ y) := by
  have tA := (hρ.tame_expect (hD.tame_source κ) (insert κ S)).mul (hρ.tame.marginal (insert κ S))
  have zero {y : ℝ} (hy : |y| ≤ 1) := hρ.marginal_zero (S := insert κ S) (hz.update (κ := κ) hy)
  have hin {y : ℝ} (hy : y ∈ Ioc (-1 : ℝ) 1) : |y| ≤ 1 := abs_le.2 ⟨hy.1.le, hy.2⟩
  obtain ⟨K, hK⟩ := tA.bounded
  obtain ⟨L, hL⟩ := hρ.floor_bounded hD.mag_le_one κ.1
  have hqp (y : ℝ) : marginal (insert κ S) (fun y => G y * ρ y) (update z κ y) /
      marginal (insert κ S) ρ (update z κ y) * (Ioc (-1 : ℝ) 1).indicator (fun y =>
        expect ρ (insert κ S) (D.source κ) (update z κ y) *
          marginal (insert κ S) ρ (update z κ y)) y =
      (Ioc (-1 : ℝ) 1).indicator (fun y => expect ρ (insert κ S) (D.source κ) (update z κ y) *
        marginal (insert κ S) (fun y => G y * ρ y) (update z κ y)) y := by
    by_cases hy : y ∈ Ioc (-1 : ℝ) 1
    · rw [indicator_of_mem hy, indicator_of_mem hy]
      by_cases h0 : marginal (insert κ S) ρ (update z κ y) = 0
      · rw [h0, zero (hin hy) h0]; simp
      · field_simp
    · rw [indicator_of_notMem hy, indicator_of_notMem hy, mul_zero]
  obtain ⟨g, hg⟩ := exists_const (K := |K|)
    (p := (Ioc (-1 : ℝ) 1).indicator fun y => expect ρ (insert κ S) (D.source κ) (update z κ y) *
      marginal (insert κ S) ρ (update z κ y))
    (q := fun y => marginal (insert κ S) (fun y => G y * ρ y) (update z κ y) /
      marginal (insert κ S) ρ (update z κ y))
    (B := fun y => expect ρ (insert κ S) (D.mag κ.1) (update z κ y) *
      marginal (insert κ S) ρ (update z κ y))
    (Φ := fun y => marginal (insert κ S) (floor κ.1) (update z κ y))
    (integrable_indicator_uniform (tA.line hz))
    (fun y => by
      by_cases hy : y ∈ Ioc (-1 : ℝ) 1
      · rw [indicator_of_mem hy]
        exact (hK _ (hz.update (hin hy))).trans (le_abs_self K)
      · rw [indicator_of_notMem hy, abs_zero]; exact abs_nonneg K)
    (by simp only [hqp]; exact integrable_indicator_uniform f3)
    ((continuous_marginal (hρ.continuous_floor κ.1) hL _).comp
      (continuous_const.update κ continuous_id))
    (by simp only [hρ.floor_fiber hD.mag_le_one]; exact ordConnected_inside z)
    (by
      filter_upwards [uniform_mem, f2] with y hy e
      rw [e, tail_update, tail_eq _ hy])
    (by
      filter_upwards [uniform_mem, f1] with y hy e
      rw [tail_update, tail_eq _ hy] at e
      simp only [hqp, ← e]
      by_cases h0 : marginal (insert κ S) ρ (update z κ y) = 0
      · rw [h0, zero (hin hy) h0]; simp
      · field_simp)
    (by
      filter_upwards [uniform_abs] with y hy
      have hz' := hz.update (κ := κ) hy
      rw [mul_comm, hρ.mul_expect hz']
      exact integral_mono ((tame_of_continuous (hρ.continuous_floor κ.1)).fiber hz')
        (((hD.tame_mag κ.1).mul hρ.tame).fiber hz') fun u =>
          (hρ.floor_le κ.1 _).trans_eq (mul_comm _ _))
  refine ⟨g, ?_⟩
  filter_upwards [uniform_abs, hg] with y hy e
  by_cases h0 : marginal (insert κ S) ρ (update z κ y) = 0
  · rw [h0, zero hy h0, mul_zero]
  · rw [← e ((hρ.floor_fiber hD.mag_le_one κ.1 _).2 (hρ.fiber_inside h0)), div_mul_cancel₀ _ h0]

theorem Density.orthogonal (hρ : Density D ρ floor) (hD : D.Valid) (hκ : κ ∉ S) (hF : Tame F)
    (mG : Measurable G) (hG : Integrable G D.law)
    (h : ∀ w w' w'' : Table I C → ℝ, Smooth κ w w' → Smooth κ w' w'' → Reads (insert κ S) w →
      Reads (insert κ S) w' →
        ∫ z, G z * expect ρ (insert κ S) (D.flux κ w w') z ∂D.law = 0) :
    ∫ z, G z * (expect ρ (insert κ S) F z - expect ρ S F z) ∂D.law = 0 := by
  have hT : κ ∈ insert κ S := Finset.mem_insert_self κ S
  have rS := (reads_expect ρ S F).mono (Finset.subset_insert κ S)
  have t1 := (hρ.tame_expect hF (insert κ S)).sub (hρ.tame_expect hF S)
  have := hD.probability
  have hi := integrable_marginal (insert κ S) (hρ.integrable_weight.1 hG)
  have w1 := hρ.weak hD hT mG hG h
  have w2 := hρ.weak hD hT measurable_const (integrable_const 1)
    fun w w' w'' hw _ _ _ => hρ.integral_expect_flux hD hw
  simp only [one_mul] at w2
  have i1 := (hρ.tame_expect (hD.tame_source κ) (insert κ S)).mul_integrable hi
  rw [hρ.pairing hG t1 (fun z z' he => by rw [reads_expect ρ _ F z z' he, rS z z' he])]
  have i2 := t1.mul_integrable hi
  simp only [mul_comm (_ - _)] at i2
  rw [← integral_update κ i2]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [ae_cube, ae_update κ w1, ae_update κ w2,
    (integrable_update κ i1).prod_right_ae] with z hz f1 f2 f3
  obtain ⟨g, hg⟩ := hρ.line_const hD G hz f1 f2 f3
  have e1 : ∫ y, marginal (insert κ S) (fun y => G y * ρ y) (update z κ y) *
      (expect ρ (insert κ S) F (update z κ y) - expect ρ S F (update z κ y)) ∂uniform =
      ∫ y, g * (marginal (insert κ S) (fun y => F y * ρ y) (update z κ y) -
        expect ρ S F z * marginal (insert κ S) ρ (update z κ y)) ∂uniform := by
    refine integral_congr_ae ?_
    filter_upwards [uniform_abs, hg] with y hy e
    rw [e, (reads_expect ρ S F).update hκ, ← hρ.mul_expect (hz.update hy)]
    ring
  rw [e1, integral_const_mul, integral_sub (((hF.mul hρ.tame).marginal _).line hz)
    (((hρ.tame.marginal _).line hz).const_mul _), integral_const_mul,
    integral_marginal_update hκ ((hF.mul hρ.tame).fiber hz),
    integral_marginal_update hκ (hρ.tame.fiber hz), mul_comm (expect ρ S F z),
    hρ.mul_expect hz, sub_self, mul_zero, Pi.zero_apply]

/-- One step of the backward elimination: the readings of one coordinate are dense in what
this coordinate adds to the conditional mean. -/
theorem exists_step (hD : D.Valid) (hρ : Density D ρ floor) (hκ : κ ∉ S) (hF : Tame F)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ w w' w'' : Table I C → ℝ, Smooth κ w w' ∧ Smooth κ w' w'' ∧ Reads (insert κ S) w ∧
      Reads (insert κ S) w' ∧
      ∫ z, (expect ρ (insert κ S) (fun y => F y - D.flux κ w w' y) z - expect ρ S F z) ^ 2
        ∂D.law ≤ ε := by
  have := hD.probability
  have mem {f : Table I C → ℝ} (hf : Tame f) : MemLp f 2 D.law := by
    obtain ⟨K, hK⟩ := hf.bounded
    exact MemLp.of_bound hf.measurable.aestronglyMeasurable K (hD.cube.mono hK)
  have inn (x y : ℝ) : inner ℝ x y = x * y := by simp [mul_comm]
  let L : Submodule ℝ (Lp ℝ 2 D.law) :=
    { carrier := {f | ∃ w w' w'' : Table I C → ℝ, Smooth κ w w' ∧ Smooth κ w' w'' ∧
        Reads (insert κ S) w ∧ Reads (insert κ S) w' ∧
          f =ᵐ[D.law] expect ρ (insert κ S) (D.flux κ w w')}
      add_mem' := by
        rintro f g ⟨w, w', w'', h1, h2, h3, h4, h5⟩ ⟨v, v', v'', k1, k2, k3, k4, k5⟩
        refine ⟨_, _, _, h1.add k1, h2.add k2, fun z z' he => by simp only [h3 z z' he, k3 z z' he],
          fun z z' he => by simp only [h4 z z' he, k4 z z' he], ?_⟩
        filter_upwards [Lp.coeFn_add f g, h5, k5, hD.cube] with z e1 e2 e3 hz
        rw [e1, Pi.add_apply, e2, e3, ← expect_add hρ.tame (hD.tame_flux h1.tame h1.tame')
          (hD.tame_flux k1.tame k1.tame') hz]
        exact congrArg (fun f => expect ρ (insert κ S) f z)
          (funext fun y => by simp only [Data.flux]; ring)
      zero_mem' := by
        refine ⟨_, _, _, Smooth.const 0, Smooth.const 0, fun _ _ _ => rfl, fun _ _ _ => rfl, ?_⟩
        filter_upwards [Lp.coeFn_zero ℝ 2 D.law] with z e1
        rw [e1]
        simp [expect, marginal, Data.flux]
      smul_mem' := by
        rintro c f ⟨w, w', w'', h1, h2, h3, h4, h5⟩
        refine ⟨_, _, _, h1.const_mul c, h2.const_mul c, fun z z' he => by simp only [h3 z z' he],
          fun z z' he => by simp only [h4 z z' he], ?_⟩
        filter_upwards [Lp.coeFn_smul c f, h5] with z e1 e2
        rw [e1, Pi.smul_apply, e2, smul_eq_mul, ← expect_const_mul]
        exact congrArg (fun f => expect ρ (insert κ S) f z)
          (funext fun y => by simp only [Data.flux]; ring) }
  have hΔ := mem ((hρ.tame_expect hF (insert κ S)).sub (hρ.tame_expect hF S))
  have h1 : hΔ.toLp ∈ L.topologicalClosure := by
    rw [← L.orthogonal_orthogonal_eq_closure, Submodule.mem_orthogonal]
    intro G hG
    have h2 := hρ.orthogonal hD hκ hF (Lp.stronglyMeasurable G).measurable
      ((Lp.memLp G).integrable one_le_two) fun w w' w'' k1 k2 k3 k4 => by
        have k5 := mem (hρ.tame_expect (hD.tame_flux (κ := κ) k1.tame k1.tame') (insert κ S))
        have k6 := (Submodule.mem_orthogonal' L G).1 hG k5.toLp
          ⟨w, w', w'', k1, k2, k3, k4, k5.coeFn_toLp⟩
        rw [L2.inner_def] at k6
        refine Eq.trans (integral_congr_ae ?_) k6
        filter_upwards [k5.coeFn_toLp] with z e
        rw [e, inn]
    rw [L2.inner_def]
    refine Eq.trans (integral_congr_ae ?_) h2
    filter_upwards [hΔ.coeFn_toLp] with z e
    rw [e, inn]
  obtain ⟨l, ⟨w, w', w'', k1, k2, k3, k4, k5⟩, hl⟩ :=
    Metric.mem_closure_iff.1 h1 (√ε) (Real.sqrt_pos.2 hε)
  refine ⟨w, w', w'', k1, k2, k3, k4, ?_⟩
  have h3 : ‖hΔ.toLp - l‖ ^ 2 ≤ ε := by
    rw [dist_eq_norm] at hl
    exact (Real.le_sqrt (norm_nonneg _) hε.le).1 hl.le
  refine le_of_eq_of_le ?_ h3
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub hΔ.toLp l, hΔ.coeFn_toLp, k5, hD.cube] with z e1 e2 e3 hz
  rw [e1, Pi.sub_apply, e2, e3, inn,
    expect_sub hρ.tame hF (hD.tame_flux k1.tame k1.tame') hz]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Sweep
end
