module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Arrival.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.State.Plateau
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Mark.Clock

/-! The law of the clock uses the actual marked bridge on the given
finite graph. Only the positions in the potential use the chart. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Arrival

open Filter MeasureTheory NonGaussian Bridge Threshold
open Long (rootMass)
open Long.Cone.State (place plateau plateau_mem plateau_one)
open Height.Wave (Space)
open scoped Topology ENNReal InnerProductSpace

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : Arrival} {M v m : ℕ}
  {f w : Space → ℝ} {r : S.I → ℝ} {V c : ℝ} {e : Space}

theorem clock_nonneg (hν : IsFreeBoundaryState betaChi ν) (hw : ∀ x, 0 ≤ w x) (hr : r ≤ 1)
    (b : S.I) : 0 ≤ S.clock ν v w b r :=
  div_nonneg (Finset.sum_nonneg fun y _ => mul_nonneg (hw _) (sub_nonneg.mpr (hr y)))
    (mul_nonneg (by positivity) (Qualification.amplitude_pos hν _).le)

theorem clock_le (hν : IsFreeBoundaryState betaChi ν) (hw : ∀ x, 0 ≤ w x) (hr : 0 ≤ r)
    (b : S.I) : S.clock ν v w b r ≤ S.clock ν v w b 0 := by
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun y _ =>
    mul_le_mul_of_nonneg_left ?_ (hw _))
    (mul_nonneg (by positivity) (Qualification.amplitude_pos hν _).le)
  exact sub_le_sub_left (hr y) 1

theorem measurable_clock (S : Arrival) (ν : ProbabilityMeasure (SpinConfiguration 2)) (v : ℕ)
    (w : Space → ℝ) (b : S.I) :
    Measurable fun t : History S.I => S.clock ν v w b (t 0) := by
  unfold clock
  fun_prop

theorem Ready.bound (h : S.Ready M v) (b : S.I) :
    ∀ᵐ t ∂Marked.law S.graph S.q S.a b, 0 ≤ t 0 ∧ t 0 ≤ 1 :=
  (Marked.law_bound _ _ _ h.nonneg).mono fun _ ht => ⟨ht.1,ht.2.trans h.upper⟩

/-- The normalized law, weighted by a window of terminal vertices. -/
def law (S : Arrival) (ν : ProbabilityMeasure (SpinConfiguration 2)) (v : ℕ)
    (f w : Space → ℝ) : Measure ℝ :=
  ∑ b, ENNReal.ofReal (f (place v S.o (S.loc b)) / S.row v) •
    (Marked.law S.graph S.q S.a b).map fun t => S.clock ν v w b (t 0)

theorem Ready.law_finite (h : S.Ready M v) : IsFiniteMeasure (S.law ν v f w) := by
  have hf (b : S.I) := Marked.law_finite S.graph S.a b h.nonneg
  have hs (b : S.I) : IsFiniteMeasure (ENNReal.ofReal (f (place v S.o (S.loc b)) / S.row v) •
      (Marked.law S.graph S.q S.a b).map fun t => S.clock ν v w b (t 0)) :=
    Measure.smul_finite _ ENNReal.ofReal_ne_top
  unfold law
  infer_instance

theorem Ready.law_support (h : S.Ready M v) (hν : IsFreeBoundaryState betaChi ν)
    (hw : ∀ x, 0 ≤ w x) : S.law ν v f w (Set.Iio 0) = 0 := by
  rw [law,sum_apply]
  refine Finset.sum_eq_zero fun b _ => ?_
  rw [smul_apply,Measure.map_apply (measurable_clock S ν v w b) measurableSet_Iio,smul_eq_mul]
  have hs : (fun t : History S.I => S.clock ν v w b (t 0)) ⁻¹' Set.Iio 0 ⊆
      {t | ¬(0 ≤ t 0 ∧ t 0 ≤ 1)} :=
    fun t ht hn => (not_le_of_gt ht) (clock_nonneg hν hw hn.2 b)
  exact mul_eq_zero_of_right _ (measure_mono_null hs (ae_iff.mp (h.bound b)))

theorem Ready.integrable_clock (h : S.Ready M v) (hν : IsFreeBoundaryState betaChi ν)
    (hw : ∀ x, 0 ≤ w x) {F : ℝ → ℝ} (hF : Continuous F) (b : S.I) :
    Integrable (fun t : History S.I => F (S.clock ν v w b (t 0)))
      (Marked.law S.graph S.q S.a b) := by
  have hf := Marked.law_finite S.graph S.a b h.nonneg
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := (0:ℝ)) (b := S.clock ν v w b 0)).exists_bound_of_continuousOn
    hF.continuousOn
  refine Integrable.of_bound (hF.measurable.comp (measurable_clock S ν v w b)).aestronglyMeasurable
    C ((h.bound b).mono fun t ht => hC _ ⟨clock_nonneg hν hw ht.2 b,clock_le hν hw ht.1 b⟩)

theorem Ready.law_integral (h : S.Ready M v) (hν : IsFreeBoundaryState betaChi ν)
    (hf : ∀ x, 0 ≤ f x) (hw : ∀ x, 0 ≤ w x) {F : ℝ → ℝ} (hF : Continuous F) :
    Integrable F (S.law ν v f w) ∧ (∫ t, F t ∂S.law ν v f w) =
      (∑ b, f (place v S.o (S.loc b)) *
        ∫ t, F (S.clock ν v w b (t 0)) ∂Marked.law S.graph S.q S.a b) / S.row v := by
  have hi (b : S.I) : Integrable F ((Marked.law S.graph S.q S.a b).map
      fun t => S.clock ν v w b (t 0)) :=
    (integrable_map_measure hF.aestronglyMeasurable (measurable_clock S ν v w b).aemeasurable).mpr
      (h.integrable_clock hν hw hF b)
  have hs (b : S.I) := (hi b).smul_measure (c := ENNReal.ofReal (f (place v S.o (S.loc b)) / S.row v))
    ENNReal.ofReal_ne_top
  refine ⟨integrable_finsetSum_measure.mpr fun b _ => hs b,?_⟩
  rw [law,integral_finsetSum_measure fun b _ => hs b,Finset.sum_div]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [integral_smul_measure,ENNReal.toReal_ofReal (div_nonneg (hf _) h.row_pos.le),smul_eq_mul,
    integral_map (measurable_clock S ν v w b).aemeasurable hF.aestronglyMeasurable]
  ring

theorem Ready.law_moment (h : S.Ready M v) (hν : IsFreeBoundaryState betaChi ν)
    (hf : ∀ x, 0 ≤ f x) (hw : ∀ x, 0 ≤ w x) (j : ℕ) :
    Integrable (fun t => t^j) (S.law ν v f w) ∧
      (∫ t, t^j ∂S.law ν v f w) = S.moment ν v f w j :=
  h.law_integral hν hf hw (continuous_pow j)

/-- One shell of the cone in the direction `e`, at the terminal vertex. -/
def wedge (S : Arrival) (v : ℕ) (c : ℝ) (t : ℕ) (e : Space) (b : S.I) : Finset S.I :=
  Finset.univ.filter fun y =>
    (2:ℝ)^(v-t) ≤ ‖Height.point (S.loc y) - Height.point (S.loc b)‖ ∧
    ‖Height.point (S.loc y) - Height.point (S.loc b)‖ < 2*(2:ℝ)^(v-t) ∧
    c*(2:ℝ)^(v-t) < ⟪e,Height.point (S.loc y) - Height.point (S.loc b)⟫_ℝ

def toll (S : Arrival) (ν : ProbabilityMeasure (SpinConfiguration 2)) (v : ℕ) (V c : ℝ) (m : ℕ)
    (e : Space) (b : S.I) (r : S.I → ℝ) : ℝ :=
  ∑ t ∈ Finset.range (m+1), V * Marked.unitTime (S.wedge v c t e b) (Long.Layer.unit ν v t) r

def ends (S : Arrival) (v : ℕ) : Finset S.I :=
  Finset.univ.filter fun b => ‖place v S.o (S.loc b)‖ ≤ 4

def survive (S : Arrival) (ν : ProbabilityMeasure (SpinConfiguration 2)) (v : ℕ) (V c : ℝ)
    (m : ℕ) (e : Space) : ℝ≥0∞ :=
  ∑ b ∈ S.ends v, Marked.total S.graph S.q S.a b fun r =>
    ENNReal.ofReal (Real.exp (-S.toll ν v V c m e b r))

theorem measurable_toll (S : Arrival) (ν : ProbabilityMeasure (SpinConfiguration 2)) (v : ℕ)
    (V c : ℝ) (m : ℕ) (e : Space) (b : S.I) : Measurable (S.toll ν v V c m e b) :=
  Finset.measurable_sum _ fun _ _ => (Marked.measurable_unitTime _ _).const_mul _

/-- Every point charged by the potential lies in a shell with at least the same rate. -/
def Covered (S : Arrival) (ν : ProbabilityMeasure (SpinConfiguration 2)) (v : ℕ) (V c : ℝ)
    (m : ℕ) (e : Space) (w : Space → ℝ) : Prop :=
  ∀ b y : S.I, w (place v (S.loc b) (S.loc y)) ≠ 0 → ∃ t ≤ m, y ∈ S.wedge v c t e b ∧
    w (place v (S.loc b) (S.loc y)) ≤ V * boxSum ν (2^v) / boxSum ν (2^(v-t))

theorem Covered.clock_le (h : S.Covered ν v V c m e w) (hν : IsFreeBoundaryState betaChi ν)
    (hV : 0 ≤ V) (hr : r ≤ 1) (b : S.I) : S.clock ν v w b r ≤ S.toll ν v V c m e b r := by
  have ha : 0 < ((2:ℝ)^v)^3 * Qualification.amplitude ν (2^v) :=
    mul_pos (by positivity) (Qualification.amplitude_pos hν _)
  have hs (y : S.I) : 0 ≤ 1 - r y := sub_nonneg.mpr (hr y)
  have hu (t : ℕ) := Long.Layer.unit_pos hν v t
  have he : S.toll ν v V c m e b r = ∑ y : S.I, ∑ t ∈ Finset.range (m+1),
      if y ∈ S.wedge v c t e b then V/Long.Layer.unit ν v t * (1-r y) else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.sum_ite_mem,Finset.univ_inter,← Finset.mul_sum,Marked.unitTime,Marked.stay]
    ring
  rw [he,clock,Finset.sum_div]
  refine Finset.sum_le_sum fun y _ => ?_
  have hn (t : ℕ) : 0 ≤ (if y ∈ S.wedge v c t e b then V/Long.Layer.unit ν v t * (1-r y) else 0) := by
    split
    · exact mul_nonneg (div_nonneg hV (hu t).le) (hs y)
    exact le_rfl
  by_cases hz : w (place v (S.loc b) (S.loc y)) = 0
  · rw [hz,zero_mul,zero_div]
    exact Finset.sum_nonneg fun t _ => hn t
  obtain ⟨t,ht,hy,hw⟩ := h b y hz
  refine le_trans ?_ (Finset.single_le_sum (fun t _ => hn t) (Finset.mem_range.mpr (by omega : t < m+1)))
  rw [ite_eq_left hy,div_le_iff₀ ha]
  have hb : V/Long.Layer.unit ν v t * (((2:ℝ)^v)^3 * Qualification.amplitude ν (2^v)) =
      V * boxSum ν (2^v) / boxSum ν (2^(v-t)) := by
    have h₁ := boxSum_pos hν (2^v)
    have h₂ := boxSum_pos hν (2^(v-t))
    have h₃ := Qualification.amplitude_pos hν (2^v)
    rw [Long.Layer.unit]
    field_simp
  rw [mul_right_comm,hb]
  exact mul_le_mul_of_nonneg_right hw (hs y)

theorem Ready.survive_le (h : S.Ready M v) (hν : IsFreeBoundaryState betaChi ν) (hV : 0 ≤ V)
    (hw : ∀ x, 0 ≤ w x) (hc : S.Covered ν v V c m e w) :
    S.survive ν v V c m e ≤
      ENNReal.ofReal ((∫ t, Real.exp (-t) ∂S.law ν v (plateau 4) w) * S.row v) := by
  have hF : Continuous fun t : ℝ => Real.exp (-t) := by fun_prop
  have hn (b : S.I) : 0 ≤ ∫ t, Real.exp (-S.clock ν v w b (t 0)) ∂Marked.law S.graph S.q S.a b :=
    integral_nonneg fun t => (Real.exp_pos _).le
  rw [(h.law_integral hν (fun x => (plateau_mem 4 x).1) hw hF).2,div_mul_cancel₀ _ h.row_pos.ne',
    ENNReal.ofReal_sum_of_nonneg (fun b _ => mul_nonneg (plateau_mem ..).1 (hn b))]
  refine (Finset.sum_le_sum fun b hb => ?_).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ (S.ends v)) fun _ _ _ => zero_le)
  rw [plateau_one (Finset.mem_filter.mp hb).2,one_mul,
    Marked.law_total _ _ _ _ (show Measurable fun r => ENNReal.ofReal
      (Real.exp (-S.toll ν v V c m e b r)) from (measurable_toll S ν v V c m e b).neg.exp.ennreal_ofReal),
    ofReal_integral_eq_lintegral_ofReal (h.integrable_clock hν hw hF b)
      (.of_forall fun t => (Real.exp_pos _).le)]
  refine lintegral_mono_ae ((h.bound b).mono fun t ht => ENNReal.ofReal_le_ofReal ?_)
  exact Real.exp_le_exp.mpr (neg_le_neg (hc.clock_le hν hV ht.2 b))

/-- The local row comparison needed for a nonvanishing terminal measure. -/
def LowerOn (M : ℕ) (r : Demand) (P : ℕ → Prop) : Prop :=
  ∃ d > (0:ℝ), ∀ᶠ v in atTop, P v → ∀ S : Arrival, S.Ready M v → S.Wide r v →
    ∀ b ∈ S.panel v, d * S.row v ≤ ((2:ℝ)^v)^3 * response S.graph S.q S.a b

/-- Survival of the cone test, uniformly over all arrivals with small damage. -/
def SurvivalOn (ν : ProbabilityMeasure (SpinConfiguration 2)) (_η ρ ξ : ℝ) (M : ℕ) (r : Demand)
    (V c A : ℝ) (P : ℕ → Prop) : Prop :=
  ∀ m : ℕ, 3 ≤ m → ∃ n : ℕ, ∀ᶠ v in atTop, P v → ∀ S : Arrival, S.Ready M v →
    S.Wide r v → S.Small ν ρ v (1/((n:ℝ)+1)) → ∀ e : Space, ‖e‖ = 1 →
      S.survive ν v V c m e ≤
        ENNReal.ofReal (A * ((2:ℝ)^(ξ*m) * rootMass (boxSum ν) v m) * S.row v)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Arrival
end
