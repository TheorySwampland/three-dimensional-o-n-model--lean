module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Contact.Removal
import NonzeroQFT.AngularVolume
import Mathlib.Analysis.SpecialFunctions.Pow.Integral

/-!
# Local integrability of the nearest-neighbor weight

The weight is integrable on every ball if any two exponents add up to
less than three. Remove the closest pair one point at a time, and
integrate the removed point first. For the exponents of S21 (3) the
twelve-elevenths power satisfies this condition when γ < 3/4.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Contact

open Critical.Interaction QFTInfra.Foundation MeasureTheory Metric
open ConstructiveQFT.Model.Ising3D.ScalingLimit (ae_injective_config)
open scoped ENNReal

variable {n : ℕ} {s R : ℝ}

/-- One singular point, uniformly in its position. -/
theorem lintegral_point (hs : s < 3) (R : ℝ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ y : Point 2, ‖y‖ ≤ R →
      ∫⁻ t in closedBall (0 : Point 2) R, ENNReal.ofReal (‖t - y‖ ^ (-s)) ≤ C := by
  have hdim : Module.finrank ℝ (Point 2) = 3 := by simp [Point]
  let g (t : Point 2) := ENNReal.ofReal (‖t‖ ^ (-s))
  let B := closedBall (0 : Point 2) (2 * R)
  have hi : IntegrableOn (fun t : Point 2 => ‖t‖ ^ (-s)) B := by
    refine LocallyIntegrable.integrableOn_isCompact ?_ (isCompact_closedBall _ _)
    refine locallyIntegrable_of_norm_le_rpow (C := 1) (α := s) (by omega)
      (by rw [hdim]; exact_mod_cast hs) (Filter.Eventually.of_forall fun t => ?_)
      (Measurable.aestronglyMeasurable (by fun_prop))
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), one_mul]
  refine ⟨∫⁻ t in B, g t, ?_, fun y hy => ?_⟩
  · exact ((hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun t =>
      Real.rpow_nonneg (norm_nonneg t) _)).mp hi.2).ne
  · rw [← lintegral_indicator measurableSet_closedBall,
      ← lintegral_indicator measurableSet_closedBall,
      ← lintegral_add_right_eq_self (B.indicator g) (-y)]
    refine lintegral_mono fun t => ?_
    by_cases ht : t ∈ closedBall (0 : Point 2) R
    · have hb : t + -y ∈ B := by
        rw [mem_closedBall_zero_iff] at ht ⊢
        exact (norm_add_le _ _).trans (by rw [norm_neg]; linarith)
      rw [Set.indicator_of_mem ht, Set.indicator_of_mem hb, ← sub_eq_add_neg]
    · rw [Set.indicator_of_notMem ht]
      exact zero_le

variable {α : Fin (n + 1) → ℝ}

theorem measurable_closest (α : Fin (n + 1) → ℝ) (i : Fin (n + 1)) (k : Fin n) :
    Measurable (closest α i k) :=
  (((measurable_pi_apply i).sub (measurable_pi_apply (i.succAbove k))).norm.pow_const _).mul
    ((measurable_weight _).comp (Measurable.of_eval fun _ => measurable_pi_apply _))

theorem closest_integrable (i : Fin (n + 1)) (k : Fin n)
    (hs : α i + α (i.succAbove k) < 3) (hR : 0 ≤ R)
    (hi : IntegrableOn (weight (reduce α i k)) (closedBall 0 R)) :
    IntegrableOn (closest α i k) (closedBall 0 R) := by
  obtain ⟨C, hC, hc⟩ := lintegral_point hs R
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => Point 2) i
  have hm : MeasurePreserving e := volume_preserving_piFinSuccAbove (fun _ => Point 2) i
  let F (p : Point 2 × Config 2 n) : ℝ≥0∞ :=
    ENNReal.ofReal (‖p.1 - p.2 k‖ ^ (-(α i + α (i.succAbove k)))) *
      ENNReal.ofReal (weight (reduce α i k) p.2)
  have hp : Measurable fun p : Point 2 × Config 2 n => p.2 k :=
    (measurable_pi_apply k).comp measurable_snd
  have hF : Measurable F := by
    refine (Measurable.ennreal_ofReal ?_).mul
      ((measurable_weight _).comp measurable_snd).ennreal_ofReal
    exact (measurable_fst.sub hp).norm.pow_const _
  let D := closedBall (0 : Point 2) R ×ˢ closedBall (0 : Config 2 n) R
  have hD : MeasurableSet D := measurableSet_closedBall.prod measurableSet_closedBall
  refine ⟨(measurable_closest α i k).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall (closest_nonneg α i k))]
  have hsub : closedBall (0 : Config 2 (n + 1)) R ⊆ e ⁻¹' D := by
    intro x hx
    rw [mem_closedBall_zero_iff] at hx
    refine ⟨mem_closedBall_zero_iff.mpr ((norm_le_pi_norm x i).trans hx),
      mem_closedBall_zero_iff.mpr ((pi_norm_le_iff_of_nonneg hR).mpr fun l => ?_)⟩
    exact (norm_le_pi_norm x (i.succAbove l)).trans hx
  have he (x : Config 2 (n + 1)) : ENNReal.ofReal (closest α i k x) = F (e x) :=
    ENNReal.ofReal_mul (Real.rpow_nonneg (norm_nonneg _) _)
  have hw := (hasFiniteIntegral_iff_ofReal
    (Filter.Eventually.of_forall (weight_nonneg (reduce α i k)))).mp hi.2
  calc
    _ = ∫⁻ x in closedBall (0 : Config 2 (n + 1)) R, F (e x) := lintegral_congr he
    _ ≤ ∫⁻ x in e ⁻¹' D, F (e x) := lintegral_mono_set hsub
    _ = ∫⁻ p in D, F p := hm.setLIntegral_comp_preimage hD hF
    _ = ∫⁻ y in closedBall (0 : Config 2 n) R, ∫⁻ t in closedBall (0 : Point 2) R, F (t, y) := by
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod_symm' _ hF]
    _ ≤ ∫⁻ y in closedBall (0 : Config 2 n) R,
        C * ENNReal.ofReal (weight (reduce α i k) y) := by
      refine setLIntegral_mono' measurableSet_closedBall fun y hy => ?_
      dsimp only [F]
      rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
      gcongr
      exact hc (y k) ((norm_le_pi_norm y k).trans (mem_closedBall_zero_iff.mp hy))
    _ = C * ∫⁻ y in closedBall (0 : Config 2 n) R,
        ENNReal.ofReal (weight (reduce α i k) y) :=
      lintegral_const_mul' _ _ hC
    _ < ⊤ := ENNReal.mul_lt_top hC.lt_top hw

/-- Pairwise exponents below three suffice for any number of points. -/
theorem weight_integrable : ∀ (n : ℕ) (α : Fin n → ℝ), (∀ i, 0 ≤ α i) →
    (∀ i j, i ≠ j → α i + α j < 3) → ∀ R : ℝ, 0 ≤ R →
      IntegrableOn (weight α) (closedBall 0 R)
  | 0, α, _, _, R, _ => by
    have he : weight α = fun _ => 1 := funext fun x => Finset.prod_empty
    rw [he]
    exact integrableOn_const (isCompact_closedBall _ _).measure_lt_top.ne
  | n + 1, α, h0, hp, R, hR => by
    have hi (i : Fin (n + 1)) (k : Fin n) : IntegrableOn (closest α i k) (closedBall 0 R) := by
      refine closest_integrable i k (hp _ _ (Fin.succAbove_ne i k).symm) hR
        (weight_integrable n _ (reduce_nonneg h0 i k) (fun a b hab => ?_) R hR)
      exact (add_le_add (reduce_le h0 i k a) (reduce_le h0 i k b)).trans_lt
        (hp _ _ fun h => hab (Fin.succAbove_right_injective h))
    have hb : IntegrableOn (fun x => 1 + ∑ i, ∑ k,
        2 ^ (∑ j, α (i.succAbove j)) * closest α i k x) (closedBall 0 R) :=
      (integrableOn_const (isCompact_closedBall _ _).measure_lt_top.ne).add
        (integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ =>
          (hi i k).const_mul _)
    refine hb.mono' (measurable_weight α).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_of_ae (ae_injective_config (n + 1))] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (weight_nonneg α x)]
    exact weight_le h0 hx

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Contact
end
