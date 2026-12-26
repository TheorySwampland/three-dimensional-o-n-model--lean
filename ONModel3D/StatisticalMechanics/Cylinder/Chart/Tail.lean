module

public import ONModel3D.StatisticalMechanics.Cylinder.Chart.Distance
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Tactic

/-! A uniform, integrable Gaussian majorant for the rescaled chart. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Chart

open MeasureTheory Set Filter Rotor
open scoped Pointwise ENNReal Topology

variable {N L : ℕ+}

open Direction

variable {C b t : ℝ}

/-- The Gaussian controlling small rotations, in the product maximum norm. -/
def major (C b : ℝ) (a : Field N) : ℝ := 2 * C * Real.exp (-(b / 16) * ‖a‖ ^ 2)

theorem major_nonneg (hC : 0 ≤ C) (a : Field N) : 0 ≤ major C b a := by
  unfold major
  positivity

theorem integrable_major (N : ℕ+) (C : ℝ) (hb : 0 < b) : Integrable (major (N := N) C b) := by
  unfold major
  refine Integrable.const_mul ?_ _
  rcases subsingleton_or_nontrivial (Field N) with hs | hs
  · have he : (fun a : Field N => Real.exp (-(b / 16) * ‖a‖ ^ 2)) = fun _ => 1 := by
      funext a
      simp [Subsingleton.elim a 0]
    rw [he]
    exact integrable_const _
  apply (integrable_fun_norm_addHaar volume (f := fun r => Real.exp (-(b / 16) * r ^ 2))).mpr
  simpa only [Real.rpow_natCast, smul_eq_mul] using
    integrableOn_rpow_mul_exp_neg_mul_sq (b := b/16) (by positivity)
      (s := ((Module.finrank ℝ (Field N) - 1 : ℕ) : ℝ)) (lt_of_lt_of_le (by norm_num) (Nat.cast_nonneg _))

theorem major_tail (N : ℕ+) (C : ℝ) (hb : 0 < b) :
    Tendsto (fun R : ℝ => ∫ a in (Metric.closedBall (0 : Field N) R)ᶜ, major C b a)
      atTop (𝓝 0) := by
  let s := fun R : ℝ => (Metric.closedBall (0 : Field N) R)ᶜ
  have hu : ⋂ R, s R = ∅ := by
    refine eq_empty_of_forall_notMem fun x hx => ?_
    exact (mem_iInter.mp hx (dist x 0)) (Metric.mem_closedBall.mpr le_rfl)
  have hs : Antitone s := fun _ _ h => compl_subset_compl.mpr (Metric.closedBall_subset_closedBall h)
  have h := tendsto_setIntegral_of_antitone
    (fun R => (show MeasurableSet (s R) from measurableSet_closedBall.compl)) hs
    ⟨0, (integrable_major N C hb).integrableOn⟩
  rw [hu, setIntegral_empty] at h
  exact h

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem Patch.dominated (h : Patch N t) (hC : 0 ≤ C) (hb : 0 < b) {F : Spin N → E}
    (hf : ∀ s, ‖F s‖ ≤ C * Real.exp (-b * L.val * dist s (north N) ^ 2))
    {a : Field N} (ha : a ∈ region N L t) :
    ‖weight (scale L a) • F (point L a)‖ ≤ major C b a := by
  rw [norm_smul, Real.norm_of_nonneg (weight_nonneg _), major, mul_assoc 2]
  refine mul_le_mul (h.weight_le ha) ?_ (norm_nonneg _) (by norm_num)
  exact (hf _).trans (mul_le_mul_of_nonneg_left (h.gaussian hb ha) hC)

theorem Patch.tail (h : Patch N t) (hC : 0 ≤ C) (hb : 0 < b) {F : Spin N → E}
    (hf : ∀ s, ‖F s‖ ≤ C * Real.exp (-b * L.val * dist s (north N) ^ 2)) (R : ℝ) :
    ‖(FixedCenter.Large.Radial.area N * Real.sqrt L.val ^ (N.val - 1)) •
      (∫ s in point L '' (region N L t \ Metric.closedBall 0 R), F s ∂sphereLaw N)‖ ≤
        ∫ a in (Metric.closedBall (0 : Field N) R)ᶜ, major C b a := by
  have hm : MeasurableSet (region N L t \ Metric.closedBall 0 R) :=
    measurableSet_ball.diff measurableSet_closedBall
  rw [h.integral hm sdiff_subset F]
  refine (norm_integral_le_of_norm_le (integrable_major N C hb).integrableOn
    ((ae_restrict_mem hm).mono fun _ ha => h.dominated hC hb hf ha.1)).trans ?_
  exact setIntegral_mono_set (integrable_major N C hb).integrableOn
    (ae_of_all _ (major_nonneg hC)) (ae_of_all _ fun _ ha => ha.2)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Chart
end
