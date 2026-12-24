module

public import ONModel3D.StatisticalMechanics.Stiffness.Isotropy.FluxSlice
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! Hankel positivity of the response through a diagonal plane, centered in the
normal momentum. Only countably many normal momenta meet the boundary of the
period cube, so almost every slice depends continuously on the tangential
momentum. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Isotropy

open Filter MeasureTheory Set Ward

variable {K : Fin 3 → Fin 3 → Site → ℝ} {P : Fin 3 → Fin 3 → Momentum → ℂ} {C : ℝ}

private theorem ae_regular {p : Fin 2 → ℝ} (hp : p ∈ interior (cube 2)) :
    ∀ᵐ t ∂(volume.restrict (Icc (-Real.pi) Real.pi)),
      wrap (p 0 - t) ≠ -Real.pi ∧ shear (Fin.cons t p) ∈ interior zone \ {0} := by
  have hs : ({0} ∪ range fun n : ℤ => p 0 + Real.pi - n * (2 * Real.pi)).Countable :=
    (countable_singleton 0).union (countable_range _)
  have hio : ∀ᵐ t ∂(volume.restrict (Icc (-Real.pi) Real.pi)), t ∈ Ioo (-Real.pi) Real.pi := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
    exact ae_restrict_mem measurableSet_Ioo
  filter_upwards [hio, ae_restrict_of_ae (hs.ae_notMem volume)] with t ht hn
  have hw : wrap (p 0 - t) ≠ -Real.pi := by
    obtain ⟨n, hn'⟩ := exists_wrap (p 0 - t)
    intro h
    refine hn (.inr ⟨n, ?_⟩)
    dsimp only
    linarith
  refine ⟨hw, mem_interior_iff.mpr fun i => ?_, fun h => hn (.inl (congrFun h 0))⟩
  rw [interior_cube] at hp
  have hm := wrap_mem (p 0 - t)
  fin_cases i
  · exact abs_lt.mpr ht
  · exact abs_lt.mpr ⟨lt_of_le_of_ne hm.1 hw.symm, hm.2⟩
  · exact abs_lt.mpr (hp 1 (mem_univ 1))

private theorem continuousAt_fluxWave (h : RegularTensor K P C) {N : ℕ} (a b : Fin N → ℂ)
    {k : Momentum} (hk : k ∈ interior zone \ {0}) : ContinuousAt (fluxWave P a b) k := by
  have hw (x : Site) : ContinuousAt (wave x) k := (continuous_wave x).continuousAt
  refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => ?_
  exact (hw _).mul ((((continuousAt_const.mul (h.continuousAt 1 0 k hk)).neg.add
    (continuousAt_const.mul ((hw _).mul (h.continuousAt 1 1 k hk)))).add
    (continuousAt_const.mul ((hw _).mul (h.continuousAt 0 0 k hk)))).sub
    (continuousAt_const.mul ((hw _).mul (h.continuousAt 0 1 k hk))))

private theorem continuousAt_shear {p : Fin 2 → ℝ} {t : ℝ} (h : wrap (p 0 - t) ≠ -Real.pi) :
    ContinuousAt (fun q : Fin 2 → ℝ => shear (Fin.cons t q)) p := by
  refine continuousAt_pi.mpr fun i => ?_
  fin_cases i
  · exact continuousAt_const
  · exact (continuousAt_wrap h).comp (f := fun q : Fin 2 → ℝ => q 0 - t)
      ((continuous_apply 0).sub continuous_const).continuousAt
  · exact (continuous_apply 1).continuousAt

/-- The response as a function of the normal momentum centered at zero. -/
def fluxSection (P : Fin 3 → Fin 3 → Momentum → ℂ) (p : Fin 2 → ℝ) (ω : ℝ) : ℝ :=
  fluxProfile P p (wrap (ω + p 0 / 2))

private theorem measurable_profile (h : RegularTensor K P C) (p : Fin 2 → ℝ) :
    Measurable (fluxProfile P p) := by
  have hs : Measurable fun t : ℝ => shear (Fin.cons t p) :=
    measurable_shear.comp (continuous_cons p).measurable
  have ht : Measurable fun t : ℝ => turn (-(t - p 0 / 2)) := by
    unfold turn
    fun_prop
  exact ((Complex.measurable_re.comp ((h.measurable 0 0).comp hs)).add
    (Complex.measurable_re.comp ((h.measurable 1 1).comp hs))).sub
    ((Complex.measurable_re.comp (ht.mul ((h.measurable 1 0).comp hs))).const_mul 2)

private theorem profile_bound (h : RegularTensor K P C) (p : Fin 2 → ℝ) (t : ℝ) :
    |fluxProfile P p t| ≤ 4 * C := by
  have hr (z : ℂ) (hz : ‖z‖ ≤ C) : |z.re| ≤ C := (Complex.abs_re_le_norm z).trans hz
  have h₀ := abs_le.mp (hr _ (h.bound 0 0 (shear (Fin.cons t p))))
  have h₁ := abs_le.mp (hr _ (h.bound 1 1 (shear (Fin.cons t p))))
  have h₂ := abs_le.mp (hr (turn (-(t - p 0 / 2)) * P 1 0 (shear (Fin.cons t p))) (by
    rw [norm_mul, norm_turn, one_mul]
    exact h.bound _ _ _))
  unfold fluxProfile
  exact abs_le.mpr ⟨by linarith [h₀.1, h₁.1, h₂.2], by linarith [h₀.2, h₁.2, h₂.1]⟩

theorem integrable_fluxSection (h : RegularTensor K P C) (p : Fin 2 → ℝ) :
    IntegrableOn (fluxSection P p) (Icc (-Real.pi) Real.pi) :=
  Measure.integrableOn_of_bounded (M := 4 * C) measure_Icc_lt_top.ne
    ((measurable_profile h p).comp (measurable_wrap.comp (measurable_id.add_const _))).aestronglyMeasurable
    (.of_forall fun _ => profile_bound h p _)

/-- The cosine coefficients of the diagonal response form a Hankel matrix. -/
theorem flux_hankel (h : RegularTensor K P C) (hK : DiagonalPositive K) {p : Fin 2 → ℝ}
    (hp : p ∈ interior (cube 2)) : HankelForm (coefficient (fluxSection P p)) := by
  refine hankel_of_slice (integrable_fluxSection h p) fun N c => ?_
  let Q (t : ℝ) : ℝ := ∑ i, ∑ j, c i * c j * Real.cos (((i.val + j.val : ℕ) + 1 : ℝ) * t)
  let Ψ (k : Momentum) := fluxWave P (levelPhase p (-1) c) (levelPhase p 1 c) (shear k)
  have hm : Measurable Ψ := (measurable_fluxWave h _ _).comp measurable_shear
  have hs := slice_nonneg hm (fun k => norm_fluxWave_le h _ _ _) (flux_positive h hK _ _) hp
    ((ae_regular hp).mono fun t ht => (continuousAt_fluxWave h _ _ ht.2).comp
      (f := fun q : Fin 2 → ℝ => shear (Fin.cons t q)) (continuousAt_shear ht.1))
  have hi : Integrable (fun t : ℝ => Ψ (Fin.cons t p)) (volume.restrict (Icc (-Real.pi) Real.pi)) :=
    Measure.integrableOn_of_bounded measure_Icc_lt_top.ne
      (hm.comp (continuous_cons p).measurable).aestronglyMeasurable
      (.of_forall fun t => norm_fluxWave_le h _ _ _)
  have hq (t : ℝ) : Q (wrap t - p 0 / 2) = Q (t - p 0 / 2) := by
    obtain ⟨n, hn⟩ := exists_wrap t
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hn, show ((i.val + j.val : ℕ) + 1 : ℝ) * (t - n * (2 * Real.pi) - p 0 / 2) =
      ((i.val + j.val : ℕ) + 1 : ℝ) * (t - p 0 / 2) -
        ((((i.val + j.val : ℕ) + 1 : ℤ) * n : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring,
      Real.cos_sub_int_mul_two_pi]
  refine hs.trans_eq ?_
  refine ((integral_re hi).symm.trans (integral_congr_ae (.of_forall fun t =>
    fluxWave_re h p c t))).trans ?_
  refine (integral_wrap (fun t => fluxProfile P p t * Q (t - p 0 / 2)) (p 0 / 2)).symm.trans ?_
  refine integral_congr_ae (.of_forall fun ω => ?_)
  dsimp only
  rw [hq, add_sub_cancel_right]
  rfl

/-- Near the origin the response is the flux of the original symbols. -/
theorem fluxSection_eq {a b ω : ℝ} (hω : |a| + |ω| < Real.pi) :
    fluxSection P ![2 * a, b] ω = (P 0 0 ![a + ω, a - ω, b]).re + (P 1 1 ![a + ω, a - ω, b]).re -
      2 * (turn (-ω) * P 1 0 ![a + ω, a - ω, b]).re := by
  have ha := abs_le.mp (le_refl |a|)
  have ho := abs_le.mp (le_refl |ω|)
  have h₁ : wrap (ω + 2 * a / 2) = a + ω := by
    rw [wrap_of_mem ⟨by linarith, by linarith⟩]
    ring
  have h₂ : wrap (2 * a - (a + ω)) = a - ω := by
    rw [wrap_of_mem ⟨by linarith, by linarith⟩]
    ring
  have h₃ : shear (Fin.cons (a + ω) ![2 * a, b]) = ![a + ω, a - ω, b] := by
    funext i
    fin_cases i
    · rfl
    · exact h₂
    · rfl
  rw [fluxSection, Matrix.cons_val_zero, h₁, fluxProfile, h₃, Matrix.cons_val_zero]
  congr 5
  ring

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Isotropy
end
