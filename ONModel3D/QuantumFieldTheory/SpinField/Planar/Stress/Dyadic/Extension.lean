module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Prediction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Truncation

/-!
# Extending the projected coefficient to integrable probes

The dual bound controls the first absolute moment in any fixed
sufficiently large surrounding cube. This gives a unique coefficient
for a local approximation converging in each such cube.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction

open Filter MeasureTheory
open scoped Topology

/-- The extension is fixed once `L` is given on bounded probes. -/
def integrableCoefficient (L : Observable → ℝ) (X : Observable) : ℝ :=
  limUnder atTop fun j => L (orbitCut X j)

variable {p : Part} {X Y U : Observable} {L : Observable → ℝ} {w : ℕ → ℝ} {r : ℕ}

theorem integrableCoefficient_eq (L : Observable → ℝ) (hX : IsBoundedObservable X) :
    integrableCoefficient L X = L X := by
  apply Tendsto.limUnder_eq
  apply tendsto_const_nhds.congr'
  filter_upwards [orbitCut_eq_of_bounded hX] with j hj
  rw [hj]

private theorem integral_triangle {F G Z : Observable} {μ : Measure (SpinConfiguration 2)}
    (hF : Integrable F μ) (hG : Integrable G μ) (hZ : Integrable Z μ) :
    (∫ σ, |F σ - G σ| ∂μ) ≤ (∫ σ, |F σ - Z σ| ∂μ) + ∫ σ, |G σ - Z σ| ∂μ := by
  have hi (A : Observable) (hA : Integrable A μ) : Integrable (fun σ => |A σ - Z σ|) μ :=
    (hA.sub hZ).abs
  rw [← integral_add (hi _ hF) (hi _ hG)]
  refine integral_mono (hF.sub hG).abs ((hi _ hF).add (hi _ hG)) ?_
  intro σ
  exact (abs_sub_le (F σ) (Z σ) (G σ)).trans_eq (congrArg (_ + ·) (abs_sub_comm _ _))

namespace HasDualBound

private theorem tendsto_dist {ι : Type} {l : Filter ι} {f g : ι → Observable}
    (hd : HasDualBound (Admissible p) L w) (hw : ∀ n, 0 < w n)
    (hX : IntegrableProbe p X) (hr : DependsOn X (box r : Set Site))
    (hf : ∀ i, Admissible p (f i) ∧ DependsOn (f i) (box r : Set Site))
    (hg : ∀ i, Admissible p (g i) ∧ DependsOn (g i) (box r : Set Site))
    (hf' : ∀ n, 0 < n → r ≤ n →
      Tendsto (fun i => ∫ σ, |f i σ - X σ| ∂(freeCube n).toMeasure) l (𝓝 0))
    (hg' : ∀ n, 0 < n → r ≤ n →
      Tendsto (fun i => ∫ σ, |g i σ - X σ| ∂(freeCube n).toMeasure) l (𝓝 0)) :
    Tendsto (fun i => dist (L (f i)) (L (g i))) l (𝓝 0) := by
  obtain ⟨A, hA, ha⟩ := hd.estimate
  obtain ⟨n, hn, hrn, h⟩ := ((eventually_gt_atTop 0).and ((eventually_ge_atTop r).and ha)).exists
  have ht := ((((hf' n hn hrn).add (hg' n hn hrn)).const_mul ((n : ℝ) ^ 3)).const_mul A).div_const
    (w n)
  rw [zero_add, mul_zero, mul_zero, zero_div] at ht
  refine squeeze_zero (fun _ => dist_nonneg) (fun i => ?_) ht
  rw [Real.dist_eq, le_div_iff₀ (hw n)]
  obtain ⟨hsub, he⟩ := hd.subtraction _ _ (hf i).1 (hg i).1
  have hdep : DependsOn (f i - g i) (box n : Set Site) := by
    intro σ τ hστ
    rw [Pi.sub_apply, Pi.sub_apply, dependsOn_box_mono hrn (hf i).2 hστ,
      dependsOn_box_mono hrn (hg i).2 hστ]
  rw [← he]
  apply (h _ hsub hdep).trans
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) hA.le
  exact (prediction_le_integral hn hsub.1 ((IsBoundedObservable.of_admissible hsub).integrable _)).trans
    (integral_triangle ((IsBoundedObservable.of_admissible (hf i).1).integrable _)
      ((IsBoundedObservable.of_admissible (hg i).1).integrable _) (hX.integrable_free hr hn hrn))

/-- The canonical truncation sequence is Cauchy by the bound on a
single cube containing the entire original support. -/
theorem tendsto_cut (hd : HasDualBound (Admissible p) L w) (hw : ∀ n, 0 < w n)
    (hX : IntegrableProbe p X) :
    Tendsto (fun j => L (orbitCut X j)) atTop (𝓝 (integrableCoefficient L X)) := by
  obtain ⟨r, hr⟩ := hX.supported
  have hc : CauchySeq (fun j => L (orbitCut X j)) := by
    rw [cauchySeq_iff_tendsto_dist_atTop_0, ← prod_atTop_atTop_eq]
    exact hd.tendsto_dist (f := fun i : ℕ × ℕ => orbitCut X i.1)
      (g := fun i => orbitCut X i.2) hw hX hr
      (fun _ => ⟨hX.admissible_cut _, orbitCut_dependsOn hr _⟩)
      (fun _ => ⟨hX.admissible_cut _, orbitCut_dependsOn hr _⟩)
      (fun _ hn he => (orbitCut_L1 hX.measurable (hX.integrable_free hr hn he)).comp tendsto_fst)
      (fun _ hn he => (orbitCut_L1 hX.measurable (hX.integrable_free hr hn he)).comp tendsto_snd)
  obtain ⟨_, hl⟩ := cauchySeq_tendsto_of_complete hc
  unfold integrableCoefficient
  rwa [hl.limUnder_eq]

/-- Every approximation on the same support with local first-moment
convergence gives the same coefficient. -/
theorem tendsto_coefficient (hd : HasDualBound (Admissible p) L w) (hw : ∀ n, 0 < w n)
    (hX : IntegrableProbe p X) (hr : DependsOn X (box r : Set Site)) {f : ℕ → Observable}
    (hf : ∀ i, Admissible p (f i) ∧ DependsOn (f i) (box r : Set Site))
    (ht : ∀ n, 0 < n → r ≤ n →
      Tendsto (fun i => ∫ σ, |f i σ - X σ| ∂(freeCube n).toMeasure) atTop (𝓝 0)) :
    Tendsto (fun i => L (f i)) atTop (𝓝 (integrableCoefficient L X)) :=
  (hd.tendsto_cut hw hX).congr_dist (hd.tendsto_dist (f := orbitCut X) (g := f) hw hX hr
    (fun _ => ⟨hX.admissible_cut _, orbitCut_dependsOn hr _⟩) hf
    (fun _ hn h => orbitCut_L1 hX.measurable (hX.integrable_free hr hn h)) ht)

/-- Linearity on differences survives passage to integrable local responses. -/
theorem coefficient_sub (hd : HasDualBound (Admissible p) L w) (hw : ∀ n, 0 < w n)
    (hX : IntegrableProbe p X) (hY : IntegrableProbe p Y) :
    integrableCoefficient L (X - Y) = integrableCoefficient L X - integrableCoefficient L Y := by
  obtain ⟨r, hr⟩ := hX.supported
  obtain ⟨s, hs⟩ := hY.supported
  have h₁ := dependsOn_box_mono (le_max_left r s) hr
  have h₂ := dependsOn_box_mono (le_max_right r s) hs
  have hsub {F G : Observable} (hf : DependsOn F (box (max r s) : Set Site))
      (hg : DependsOn G (box (max r s) : Set Site)) :
      DependsOn (F - G) (box (max r s) : Set Site) := by
    intro σ τ he
    rw [Pi.sub_apply, Pi.sub_apply, hf he, hg he]
  let f := fun j => orbitCut X j - orbitCut Y j
  have ha (j : ℕ) : Admissible p (f j) ∧ DependsOn (f j) (box (max r s) : Set Site) :=
    ⟨(hX.admissible_cut j).sub (hY.admissible_cut j),
      hsub (orbitCut_dependsOn h₁ j) (orbitCut_dependsOn h₂ j)⟩
  have ht : Tendsto (fun j => L (f j)) atTop (𝓝 (integrableCoefficient L (X - Y))) := by
    apply hd.tendsto_coefficient hw (hX.sub hY) (hsub h₁ h₂) ha
    intro n hn he
    have hi := hX.integrable_free h₁ hn he
    have hj := hY.integrable_free h₂ hn he
    have hh := (orbitCut_L1 hX.measurable hi).add (orbitCut_L1 hY.measurable hj)
    rw [zero_add] at hh
    refine squeeze_zero (fun _ => integral_nonneg fun _ => abs_nonneg _) (fun j => ?_) hh
    have hi' : Integrable (fun σ => |orbitCut X j σ - X σ|) (freeCube n).toMeasure :=
      (((orbitCut_bounded hX.measurable j).integrable _).sub hi).abs
    have hj' : Integrable (fun σ => |orbitCut Y j σ - Y σ|) (freeCube n).toMeasure :=
      (((orbitCut_bounded hY.measurable j).integrable _).sub hj).abs
    rw [← integral_add hi' hj']
    refine integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _) (hi'.add hj') ?_
    filter_upwards with σ
    simp only [f, Pi.sub_apply]
    rw [sub_sub_sub_comm]
    exact abs_sub _ _
  apply tendsto_nhds_unique ht
  refine ((hd.tendsto_cut hw hX).sub (hd.tendsto_cut hw hY)).congr' (.of_forall fun j => ?_)
  exact (hd.subtraction _ _ (hX.admissible_cut j) (hY.admissible_cut j)).2.symm

/-- The very same constant in the dual bound applies after extension. -/
theorem extend (hd : HasDualBound (Admissible p) L w) (hw : ∀ n, 0 < w n) :
    HasDualBound (IntegrableProbe p) (integrableCoefficient L) w := by
  refine ⟨fun _ _ hX hY => ⟨hX.sub hY, hd.coefficient_sub hw hX hY⟩, ?_⟩
  obtain ⟨A, hA, ha⟩ := hd.estimate
  refine ⟨A, hA, ?_⟩
  filter_upwards [ha, eventually_gt_atTop 0] with n hb hn X hx hs
  refine le_of_tendsto_of_tendsto ((hd.tendsto_cut hw hx).abs.mul_const (w n))
    (((hx.tendsto_prediction hs hn le_rfl).const_mul ((n : ℝ) ^ 3)).const_mul A) ?_
  exact .of_forall fun j => hb _ (hx.admissible_cut j) (orbitCut_dependsOn hs j)

theorem coefficient_smul (hd : HasDualBound (Admissible p) L w) (hw : ∀ n, 0 < w n)
    (hL : ∀ Z, Admissible p Z → ∀ b : ℝ, L (b • Z) = b * L Z)
    (hX : IntegrableProbe p X) (a : ℝ) :
    integrableCoefficient L (a • X) = a * integrableCoefficient L X := by
  obtain ⟨r, hr⟩ := hX.supported
  have hsub {F : Observable} (hf : DependsOn F (box r : Set Site)) :
      DependsOn (a • F) (box r : Set Site) := by
    intro σ τ he
    exact congrArg (a * ·) (hf he)
  have ht : Tendsto (fun j => L (a • orbitCut X j)) atTop
      (𝓝 (integrableCoefficient L (a • X))) := by
    refine hd.tendsto_coefficient hw (hX.smul a) (hsub hr)
      (f := fun j => a • orbitCut X j)
      (fun j => ⟨(hX.admissible_cut j).smul a, hsub (orbitCut_dependsOn hr j)⟩) ?_
    intro n hn he
    have hi := (orbitCut_L1 hX.measurable (hX.integrable_free hr hn he)).const_mul |a|
    simpa only [Pi.smul_apply, smul_eq_mul, ← mul_sub, abs_mul, integral_const_mul, mul_zero] using hi
  exact tendsto_nhds_unique ht (((hd.tendsto_cut hw hX).const_mul a).congr'
    (.of_forall fun j => (hL _ (hX.admissible_cut j) a).symm))

end HasDualBound

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end
