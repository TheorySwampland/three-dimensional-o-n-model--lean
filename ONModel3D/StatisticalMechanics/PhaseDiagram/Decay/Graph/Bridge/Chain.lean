module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Cut.Mean
public import Mathlib.MeasureTheory.Measure.Prod

/-! The times of one ordinary bridge as a measure, traceaxis/active.md, section on the
absolute time. A word spends one independent stay at each of its letters. The measure
does not depend on the squared radii, which only bound the total time at every site. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Graph.Bridge

open MeasureTheory Set
open scoped ENNReal
open QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain
open QuantumFieldTheory.SpinField.NonGaussian
open QuantumFieldTheory.SpinField.NonGaussian.Bridge (vacuum vacuum_mono)

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] {F : Reading I} {q : I → ℝ}

omit [Fintype I] in
/-- The law of the times of a word, with Lebesgue measure for every stay. -/
def stays : List I → Measure (I → ℝ)
  | [] => Measure.dirac 0
  | a :: w => ((volume.restrict (Ioi (0 : ℝ))).prod (stays w)).map
      fun p => p.2 + Pi.single a p.1

omit [Fintype I] in
theorem measurable_add_stay (a : I) :
    Measurable fun p : ℝ × (I → ℝ) => p.2 + Pi.single a p.1 := by
  refine measurable_pi_iff.mpr fun x => ((measurable_pi_apply x).comp measurable_snd).add ?_
  by_cases h : x = a
  · subst h; simpa using measurable_fst
  · simp [Pi.single_eq_of_ne h]

omit [Fintype I] in
instance (w : List I) : SFinite (stays w) := by
  induction w with
  | nil => exact inferInstanceAs (SFinite (Measure.dirac _))
  | cons a w ih => exact inferInstanceAs (SFinite (Measure.map _ _))

/-- The times strictly below the squared radii `q`. -/
def below (q : I → ℝ) : Set (I → ℝ) := {T | ∀ x, T x < q x}

omit [DecidableEq I] in
theorem measurableSet_below (q : I → ℝ) : MeasurableSet (below q) := by
  simp only [below, ofPred_forall]
  exact MeasurableSet.iInter fun x => measurableSet_lt (measurable_pi_apply x) measurable_const

theorem stays_nonneg (w : List I) : ∀ᵐ T ∂stays w, 0 ≤ T := by
  have hs : MeasurableSet {T : I → ℝ | 0 ≤ T} := by
    simp only [Pi.le_def, ofPred_forall]
    exact MeasurableSet.iInter fun x => measurableSet_le measurable_const (measurable_pi_apply x)
  induction w with
  | nil => exact (ae_dirac_iff hs).mpr le_rfl
  | cons a w ih =>
    refine (ae_map_iff (measurable_add_stay a).aemeasurable hs).mpr ?_
    refine (Measure.ae_prod_iff_ae_ae (measurable_add_stay a hs)).mpr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    filter_upwards [ih] with T hT
    exact add_nonneg hT (Pi.single_nonneg.mpr (le_of_lt ht))

omit [DecidableEq I] in
theorem measurable_read (hF : Measurable F) (q : I → ℝ) :
    Measurable ((below q).indicator fun T => F (q - T)) :=
  (hF.comp (measurable_const.sub measurable_id)).indicator (measurableSet_below q)

/-- A chain operator integrates the radii left by the times of its word. -/
theorem integrate_stays (w : List I) (hF : Measurable F) (hq : ∀ x, 0 < q x) :
    integrate w F q = ∫⁻ T, (below q).indicator (fun T => F (q - T)) T ∂stays w := by
  induction w generalizing q with
  | nil =>
    rw [stays, lintegral_dirac' _ (measurable_read hF q), indicator_of_mem (by simpa [below] using hq),
      sub_zero]
    rfl
  | cons a w ih =>
    have hm : Measurable fun p : ℝ × (I → ℝ) =>
        (below q).indicator (fun T => F (q - T)) (p.2 + Pi.single a p.1) :=
      (measurable_read hF q).comp (measurable_add_stay a)
    rw [stays, lintegral_map (measurable_read hF q) (measurable_add_stay a),
      lintegral_prod _ hm.aemeasurable, integrate, primitive]
    have hl : ∀ t ∈ Ioo 0 (q a), integrate w F (Function.update q a t) =
        ∫⁻ T, (below (Function.update q a t)).indicator
          (fun T => F (Function.update q a t - T)) T ∂stays w := fun t ht => ih fun x => by
      by_cases h : x = a
      · subst h; simpa using ht.1
      · simpa [Function.update_of_ne h] using hq x
    rw [setLIntegral_congr_fun measurableSet_Ioo hl, ← lintegral_indicator measurableSet_Ioo,
      ← lintegral_indicator measurableSet_Ioi, ← lintegral_sub_left_eq_self _ (q a)]
    refine lintegral_congr fun s => ?_
    have hu : Function.update q a (q a - s) = q - Pi.single a s := by
      funext x
      by_cases h : x = a
      · subst h; simp
      · simp [Function.update_of_ne h, Pi.single_eq_of_ne h]
    have he (T : I → ℝ) : (below (q - Pi.single a s)).indicator
        (fun T => F (q - Pi.single a s - T)) T =
        (below q).indicator (fun T => F (q - T)) (T + Pi.single a s) := by
      have hm : T ∈ below (q - Pi.single a s) ↔ T + Pi.single a s ∈ below q :=
        forall_congr' fun x => lt_sub_iff_add_lt
      by_cases h : T ∈ below (q - Pi.single a s)
      · rw [indicator_of_mem h, indicator_of_mem (hm.mp h), sub_sub, add_comm]
      · rw [indicator_of_notMem h, indicator_of_notMem (mt hm.mpr h)]
    by_cases hs : 0 < s
    · rw [indicator_of_mem (show s ∈ Ioi 0 from hs)]
      by_cases hr : s < q a
      · rw [indicator_of_mem (show q a - s ∈ Ioo 0 (q a) from ⟨sub_pos.mpr hr, sub_lt_self _ hs⟩), hu]
        exact lintegral_congr he
      · rw [indicator_of_notMem (show q a - s ∉ Ioo 0 (q a) from fun h => hr (sub_pos.mp h.1))]
        refine Eq.symm ((lintegral_congr_ae ?_).trans lintegral_zero)
        filter_upwards [stays_nonneg w] with T hT
        refine indicator_of_notMem (fun h => hr ?_) _
        have ha := h a
        simp only [Pi.add_apply, Pi.single_eq_same] at ha
        have := hT a
        simp only [Pi.zero_apply] at this
        linarith
    · rw [indicator_of_notMem (show s ∉ Ioi 0 from hs),
        indicator_of_notMem (show q a - s ∉ Ioo 0 (q a) from fun h => hs (by linarith [h.2]))]

variable (g : Bridge.Graph I E)

/-- The times of a bridge between two windows, before the weight of the vacuum. -/
def chain (f h : I → ℝ) : Measure (I → ℝ) := Measure.sum fun w => mix g f h w • stays w

/-- The times of a bridge below the squared radius one. -/
def raw (f h : I → ℝ) : Measure (I → ℝ) := (chain g f h).restrict (below 1)

theorem act_chain (f h : I → ℝ) (hF : Measurable F) (hq : ∀ x, 0 < q x) :
    act (mix g f h) F q = ∫⁻ T, (below q).indicator (fun T => F (q - T)) T ∂chain g f h := by
  rw [chain, lintegral_sum_measure]
  refine tsum_congr fun w => ?_
  rw [integrate_stays w hF hq, lintegral_smul_measure, smul_eq_mul]

theorem act_raw (f h : I → ℝ) (hF : Measurable F) (hq : ∀ x, 0 < q x) (hQ : q ≤ 1) :
    act (mix g f h) F q = ∫⁻ T, (below q).indicator (fun T => F (q - T)) T ∂raw g f h := by
  rw [act_chain g f h hF hq, raw, ← lintegral_indicator (measurableSet_below 1)]
  refine lintegral_congr fun T => ?_
  by_cases hT : T ∈ below q
  · rw [indicator_of_mem (show T ∈ below 1 from fun x => (hT x).trans_le (hQ x))]
  · by_cases h : T ∈ below 1
    · rw [indicator_of_mem h, indicator_of_notMem hT]
    · rw [indicator_of_notMem h, indicator_of_notMem hT]

theorem raw_nonneg (f h : I → ℝ) : ∀ᵐ T ∂raw g f h, 0 ≤ T := by
  refine ae_restrict_of_ae (Measure.ae_sum_iff' ?_ |>.mpr fun w => Measure.ae_smul_measure
    (stays_nonneg w) _)
  simp only [Pi.le_def, ofPred_forall]
  exact MeasurableSet.iInter fun x => measurableSet_le measurable_const (measurable_pi_apply x)

theorem raw_below (f h : I → ℝ) : ∀ᵐ T ∂raw g f h, T ∈ below 1 :=
  ae_restrict_mem (measurableSet_below 1)

theorem lintegral_raw (f h : I → ℝ) {A : (I → ℝ) → ℝ≥0∞} (hA : Measurable A) :
    ∫⁻ T, A T ∂raw g f h = act (mix g f h) (fun r => A (1 - r)) 1 := by
  have hB : Measurable fun r : I → ℝ => A (1 - r) := hA.comp (measurable_const.sub measurable_id)
  rw [act_raw g f h (q := 1) hB (fun _ => one_pos) le_rfl]
  refine lintegral_congr_ae ?_
  filter_upwards [raw_below g f h] with T hT
  rw [indicator_of_mem hT, sub_sub_cancel]

/-- The two ends of a bridge may be exchanged. -/
theorem raw_swap (f h : I → ℝ) : raw g f h = raw g h f := by
  refine Measure.ext fun S hS => ?_
  have hm : Measurable (S.indicator fun _ => (1 : ℝ≥0∞)) := measurable_const.indicator hS
  have hs (μ : Measure (I → ℝ)) : μ S = ∫⁻ T, S.indicator (fun _ => 1) T ∂μ := by
    rw [lintegral_indicator_const hS, one_mul]
  have hB : Measurable fun r : I → ℝ => S.indicator (fun _ => (1 : ℝ≥0∞)) (1 - r) :=
    hm.comp (measurable_const.sub measurable_id)
  rw [hs, hs, lintegral_raw g f h hm, lintegral_raw g h f hm, Site.mix_flip g f h hB]

instance (f h : I → ℝ) : IsFiniteMeasure (raw g f h) := by
  refine ⟨?_⟩
  have h₁ := lintegral_raw g f h (A := fun _ => 1) measurable_const
  rw [lintegral_const, one_mul] at h₁
  rw [h₁]
  have hz (r : I → ℝ) (hr : 0 ≤ r) : (1 : ℝ≥0∞) ≤ Z g r := by
    have h₀ : vacuum g 0 = 1 := by simp [vacuum, XY.partition, XY.angleWeight, Bridge.Graph.weaken]
    rw [Z, ← ENNReal.ofReal_one, ← h₀]
    exact ENNReal.ofReal_le_ofReal (vacuum_mono g hr)
  refine (Marks.below _ zero_le_one fun r hr _ => hz r hr).trans_lt ?_
  rw [mix_apply]
  refine ENNReal.sum_lt_top.mpr fun a _ => ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (ENNReal.sum_lt_top.mpr fun b _ => ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_)
  rw [read_simple g a b zero_le_one]
  exact ENNReal.mul_lt_top (Z_top g _).lt_top ENNReal.ofReal_lt_top

/-- A mark of the time at `x` cuts a bridge into two bridges that end at `x`. -/
theorem raw_cut (f h : I → ℝ) (x : I) {A : (I → ℝ) → ℝ≥0∞} (hA : Measurable A) :
    ∫⁻ T, ENNReal.ofReal (T x) * A T ∂raw g f h =
      ∫⁻ T, ∫⁻ S, (below 1).indicator A (T + S) ∂raw g h (Pi.single x 1)
        ∂raw g f (Pi.single x 1) := by
  have hB : Measurable fun r : I → ℝ => A (1 - r) := hA.comp (measurable_const.sub measurable_id)
  have hC := measurable_act (mix g (Pi.single x 1) h) hB
  have hx : Measurable fun T : I → ℝ => ENNReal.ofReal (T x) * A T :=
    (measurable_pi_apply x).ennreal_ofReal.mul hA
  have hs : (fun r : I → ℝ => ENNReal.ofReal ((1 - r) x) * A (1 - r)) =
      spend x ((1 : I → ℝ) x) fun r => A (1 - r) := rfl
  rw [lintegral_raw g f h hx, hs]
  change timed x (mix g f h) _ 1 = _
  rw [← Signed.two_legs_mix g f h x hB, act_raw g _ f (q := 1) hC (fun _ => one_pos) le_rfl,
    raw_swap g (Pi.single x 1) f]
  refine lintegral_congr_ae ?_
  filter_upwards [raw_below g f (Pi.single x 1), raw_nonneg g f (Pi.single x 1)] with T hT h₀
  rw [indicator_of_mem hT, act_raw g _ h (q := 1 - T) hB (fun y => sub_pos.mpr (hT y)) (sub_le_self _ h₀),
    raw_swap g (Pi.single x 1) h]
  refine lintegral_congr fun S => ?_
  have hm : S ∈ below (1 - T) ↔ T + S ∈ below 1 := forall_congr' fun y => lt_sub_iff_add_lt'
  by_cases hS : S ∈ below (1 - T)
  · rw [indicator_of_mem hS, indicator_of_mem (hm.mp hS), sub_sub, sub_sub_cancel]
  · rw [indicator_of_notMem hS, indicator_of_notMem (mt hm.mpr hS)]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Graph.Bridge
end
