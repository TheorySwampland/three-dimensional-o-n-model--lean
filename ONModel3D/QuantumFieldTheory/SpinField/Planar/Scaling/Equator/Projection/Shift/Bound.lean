module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Shift.Tail
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Shift.Interior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Shift.Continuity


/-!
# A bound on the entire closed strip
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Shift

open Critical QFTInfra.Foundation Inversion ConformalFieldTheory.Ward
open UniqueCFT.Diamond (minkowski time)
open scoped Real Topology


open UniqueCFT.Modular Complex Set Filter Metric MeasureTheory QFTInfra.WightmanAxiom

private theorem to_closed {F : ℂ → ℂ} (hc : ContinuousOn F Borchers.strip) {C : ℝ}
    (h : ∀ z ∈ Borchers.interior, ‖F z‖ ≤ C) (z : ℂ) (hz : z ∈ Borchers.strip) :
    ‖F z‖ ≤ C := by
  have hh : z.im ∈ closure (Ioo 0 π) := by
    rw [closure_Ioo Real.pi_pos.ne]
    exact hz
  obtain ⟨u, hu, ht⟩ := mem_closure_iff_seq_limit.mp hh
  let w (n : ℕ) := (z.re : ℂ) + u n * I
  have hw (n : ℕ) : w n ∈ Borchers.interior := by
    change 0 < (w n).im ∧ (w n).im < π
    simpa only [w, add_im, ofReal_im, zero_add, mul_I_im, ofReal_re] using
      (show 0 < u n ∧ u n < π from hu n)
  have hw' : Tendsto w atTop (𝓝 z) := by
    simpa only [w, re_add_im, Function.comp_def] using
      (tendsto_const_nhds (x := (z.re : ℂ))).add
        (((continuous_ofReal.tendsto z.im).comp ht).mul_const I)
  have hw'' : Tendsto w atTop (𝓝[Borchers.strip] z) :=
    tendsto_nhdsWithin_iff.mpr ⟨hw', Eventually.of_forall fun n =>
      Borchers.punctured_le (Borchers.interior_le (hw n))⟩
  exact le_of_tendsto' ((hc z hz).tendsto.comp hw'').norm (fun n => h _ (hw n))

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {J : JointField 2 E (Fin 2)} {g f : RealTest} {Δ c : ℝ}

private theorem large (Δ c : ℝ) (hΔ : 0 ≤ Δ) (hg : Inside region g) (hf : Inside region f) :
    ∃ R B : ℝ, ∀ z ∈ Borchers.interior, R ≤ |z.re| → ‖∫ p, fixed Δ c g f z p‖ ≤ B := by
  let A := pair g f (fun _ _ => (c : ℂ))
  have hi : Integrable A := pair_integrable hg hf (pair_continuous hg hf (fun _ _ _ _ => continuousAt_const))
  obtain ⟨R, hr⟩ := denominator_far (box_compact hg hf) (fun _ h => ⟨hg.2 h.1, hf.2 h.2⟩)
  refine ⟨R, ∫ p, ‖A p‖, fun z hz ht => (norm_integral_le_integral_norm _).trans
    (integral_mono (fixed_integrable Δ c hg hf hz).norm hi.norm ?_)⟩
  intro p
  by_cases hp : p ∈ box g f
  · have hb := Real.rpow_le_rpow_of_nonpos zero_lt_one (hr p hp z ht) (neg_nonpos.mpr hΔ)
    rw [Real.one_rpow] at hb
    dsimp only [A, fixed, pair, analytic]
    simp only [norm_mul, norm_cpow_real]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_right (norm_nonneg _) hb) (norm_nonneg _)) (norm_nonneg _)
  · exact (show ‖fixed Δ c g f z p‖ = 0 by rw [fixed, outside hp, norm_zero]).trans_le (norm_nonneg _)

theorem matrix_bound (ht : TwoPoint J Δ c) (hΔ : 0 ≤ Δ)
    (hg : Inside region g) (hf : Inside region f) :
    ∃ B : ℝ, ∀ z ∈ Borchers.strip, ‖matrix Δ c g hf z‖ ≤ B := by
  obtain ⟨R, B, hb⟩ := large Δ c hΔ hg hf
  have hc := continuous_matrix ht hΔ hg hf
  have hs : IsClosed Borchers.strip :=
    (isClosed_le continuous_const continuous_im).inter (isClosed_le continuous_im continuous_const)
  obtain ⟨D, hd⟩ := ((isCompact_closedBall (0:ℂ) (R+π)).inter_right hs).exists_bound_of_continuousOn
    (hc.mono inter_subset_right)
  refine ⟨max B D, to_closed hc (fun z hz => ?_)⟩
  rcases le_total R |z.re| with h | h
  · rw [matrix_formula ht hg hf hz]
    exact (hb z hz h).trans (le_max_left _ _)
  · have hm : z ∈ closedBall (0:ℂ) (R+π) := by
      rw [mem_closedBall, dist_zero_right]
      refine (norm_le_abs_re_add_abs_im _).trans (add_le_add h ?_)
      rw [abs_of_pos hz.1]
      exact hz.2.le
    exact (hd z ⟨hm, Borchers.punctured_le (Borchers.interior_le hz)⟩).trans (le_max_right _ _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Shift
end
