module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Mean.Support
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Translation
import Mathlib.Probability.Moments.Variance

/-! The centered error of the private letters adds in variance across disjoint boxes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Spin

open Reference Letter.Packet.Field MeasureTheory ProbabilityTheory Finset Filter
open StatisticalMechanics (move moveIndex)
open UniqueCFT.Observation (finiteLaw finiteLaw_probability integral_finiteLaw)
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {n : ℕ}

/-- The same table is evaluated at the letters in the translated box. -/
def letter (u : Site) (f : (↥(box n) → A) → ℝ) (σ : Site → A) : ℝ :=
  f (fun j => σ (u + j.val))

theorem letter_measurable (u : Site) (f : (↥(box n) → A) → ℝ) :
    Measurable (letter u f) :=
  (measurable_of_finite f).comp (Measurable.of_eval fun j => measurable_pi_apply (u + j.val))

omit [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem letter_norm (u : Site) (f : (↥(box n) → A) → ℝ) (σ : Site → A) :
    ‖letter u f σ‖ ≤ ‖f‖ :=
  norm_le_pi_norm f (fun j : ↥(box n) => σ (u + j.val))

/-- The conditional mean transports the reader to the box center. -/
theorem letter_integral (W : Reader A) (ω : Field 2) (u : Site)
    (f : (↥(box n) → A) → ℝ) :
    (∫ σ, letter u f σ ∂W.sensor.given ω) = mean W n f (Meet.Restart.shift u ω) := by
  let s := move u (box n)
  let e := moveIndex u (box n)
  let F := fun r : ↥s → A => f (r ∘ e)
  change (∫ σ, F (s.restrict σ) ∂W.sensor.given ω) = _
  rw [← integral_map (Finset.measurable_restrict s).aemeasurable
    (measurable_of_finite F).aestronglyMeasurable, Sensor.given_restrict,
    integral_finiteLaw (fun r => ((UniqueCFT.Report.Law.array
      (fun j : ↥s => W.sensor.read ω j)).positive r).le)]
  unfold mean
  refine Fintype.sum_equiv (e.symm.arrowCongr (Equiv.refl A)) _ _ fun r => ?_
  change (∏ j : ↥s, (W.sensor.read ω j.val).mass (r j)) * f (r ∘ e) =
    f (r ∘ e) * ∏ j : ↥(box n), (W.sensor.read (Meet.Restart.shift u ω) j.val).mass (r (e j))
  rw [mul_comm]
  apply congrArg (f (r ∘ e) * ·)
  symm
  refine Fintype.prod_equiv e _ _ fun j => ?_
  change (W.law (ω.comp ((Reference.translate u).comp (Reference.translate j.val)))).mass (r (e j)) =
    (W.law (ω.comp (Reference.translate (u + j.val)))).mass (r (e j))
  rw [Reference.translate_add]

theorem mean_norm_le (W : Reader A) (ω : Field 2) (u : Site)
    (f : (↥(box n) → A) → ℝ) :
    ‖mean W n f (Meet.Restart.shift u ω)‖ ≤ ‖f‖ := by
  rw [← letter_integral W ω u f]
  refine (norm_integral_le_integral_norm (letter u f)).trans ?_
  have h := integral_mono_of_nonneg
    (Eventually.of_forall fun σ => norm_nonneg (letter u f σ))
    (integrable_const (μ := W.sensor.given ω) ‖f‖)
    (Eventually.of_forall (letter_norm u f))
  simpa only [integral_const, probReal_univ, one_smul] using h

private theorem letter_indep (W : Reader A) (ω : Field 2) {u v : Site}
    (h : Disjoint (move u (box n)) (move v (box n)))
    (f g : (↥(box n) → A) → ℝ) :
    IndepFun (letter u f) (letter v g) (W.sensor.given ω) := by
  let _ (j : Site) : IsProbabilityMeasure (finiteLaw (W.sensor.read ω j).mass) :=
    finiteLaw_probability (fun a => ((W.sensor.read ω j).positive a).le) (W.sensor.read ω j).total
  have hi : iIndepFun (fun j (σ : Site → A) => σ j) (W.sensor.given ω) :=
    iIndepFun_infinitePi (P := fun j => finiteLaw (W.sensor.read ω j).mass)
      (X := fun _ => id) (fun _ => measurable_id)
  exact (hi.indepFun_finset _ _ h (fun j => measurable_pi_apply j)).comp
    (measurable_of_finite (fun r : ↥(move u (box n)) → A => f (r ∘ moveIndex u (box n))))
    (measurable_of_finite (fun r : ↥(move v (box n)) → A => g (r ∘ moveIndex v (box n))))

variable {I : Type*} [Fintype I]

/-- The private fluctuation of a weighted sum on disjoint translated boxes
has second moment at most the sum of the squared table sup norms. -/
theorem draw_square (W : Reader A) (x : I → Site)
    (hd : Pairwise fun i j => Disjoint (move (x i) (box n)) (move (x j) (box n)))
    (f : I → (↥(box n) → A) → ℝ) (ω : Field 2) :
    (∫ σ, ((∑ i, f i (fun j => σ (x i + j.val))) -
      ∑ i, mean W n (f i) (Meet.Restart.shift (x i) ω)) ^ 2 ∂W.sensor.given ω) ≤
      ∑ i, ‖f i‖ ^ 2 := by
  let μ := W.sensor.given ω
  let H i := letter (x i) (f i)
  have hm (i : I) : Measurable (H i) := letter_measurable _ _
  have hp (i : I) : MemLp (H i) 2 μ :=
    MemLp.of_bound (hm i).aestronglyMeasurable ‖f i‖ (.of_forall (letter_norm _ _))
  have hs : Measurable (∑ i, H i) := by
    have he : (∑ i, H i) = (fun σ => ∑ i, H i σ) := funext fun σ => Finset.sum_apply σ univ H
    rw [he]
    exact Finset.measurable_sum _ fun i _ => hm i
  have hi : (↑(univ : Finset I) : Set I).Pairwise
      (fun i j => IndepFun (H i) (H j) μ) :=
    fun i _ j _ hij => letter_indep W ω (hd hij) (f i) (f j)
  have hmean (i : I) : (∫ σ, H i σ ∂μ) = mean W n (f i) (Meet.Restart.shift (x i) ω) :=
    letter_integral _ _ _ _
  calc
    _ = variance (∑ i, H i) μ := by
      rw [variance_eq_integral hs.aemeasurable]
      simp only [Finset.sum_apply]
      rw [integral_finsetSum _ (fun i _ => (hp i).integrable (by norm_num))]
      simp only [hmean]
      rfl
    _ = ∑ i, variance (H i) μ := IndepFun.variance_sum (fun i _ => hp i) hi
    _ ≤ ∑ i, ‖f i‖ ^ 2 := by
      apply Finset.sum_le_sum
      intro i _
      refine (variance_le_expectation_sq (hm i).aestronglyMeasurable).trans ?_
      have hsq (σ : Site → A) : H i σ ^ 2 ≤ ‖f i‖ ^ 2 := by
        rw [← sq_abs (H i σ)]
        exact pow_le_pow_left₀ (abs_nonneg _) (letter_norm (x i) (f i) σ) 2
      simp only [Pi.pow_apply]
      simpa only [integral_const, probReal_univ, one_smul] using
        integral_mono (hp i).integrable_sq (integrable_const (μ := μ) (‖f i‖ ^ 2)) hsq

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Spin
end
