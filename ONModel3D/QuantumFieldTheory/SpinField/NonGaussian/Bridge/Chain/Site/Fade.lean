module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Site.Attach
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Signed.Limit

/-! Test a fading deficit against powers of the time in the window of all marks. The Cauchy-Schwarz inequality for the endpoint law transfers the limit from the unmarked chains to the marked ones. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Site

open MeasureTheory Filter Signed
open scoped ENNReal Topology
variable {J ι : Type} [Fintype J] [DecidableEq J] {l : Filter ι} {A : ι → Trial J}

/-- The normalized value of f after k chains of the base window. -/
def after (A : Trial J) (k : ℕ) (f : (A.I → ℝ) → ℝ≥0∞) : ℝ≥0∞ :=
  iterate (mix A.graph A.w A.w) k (fun r => Z A.graph r * f r) 1 / Z A.graph 1

omit [Fintype J] [DecidableEq J] in
theorem after_mono (A : Trial J) (k : ℕ) {f h : (A.I → ℝ) → ℝ≥0∞}
    (hh : ∀ r, 0 ≤ r → r ≤ 1 → f r ≤ h r) : after A k f ≤ after A k h :=
  ENNReal.div_le_div_right (Marks.iterate_below _ _ zero_le_one fun r hr hu =>
    mul_le_mul_right (hh r hr hu) _) _

omit [Fintype J] [DecidableEq J] in
theorem after_integral (A : Trial J) (k : ℕ) {f : (A.I → ℝ) → ℝ} (hf : Continuous f)
    (hn : ∀ r, 0 ≤ r → r ≤ 1 → 0 ≤ f r) :
    after A k (fun r => ENNReal.ofReal (f r)) = ENNReal.ofReal (∫ r, f r ∂A.law k) :=
  (Marks.integral_eq A.graph A.ordinary k hf hn).symm

omit [Fintype J] [DecidableEq J] in
theorem spent_dose {I : Type} [Fintype I] {ψ r : I → ℝ} (hψ : 0 ≤ ψ) (hr : r ≤ 1) (j : ℕ) :
    spent ψ 1 r^j = ENNReal.ofReal (Marks.dose ψ 1 r^j) := by
  rw [ENNReal.ofReal_pow (Marks.dose_nonneg hψ hr),Marks.ofReal_dose hψ hr]
  rfl

omit [Fintype J] [DecidableEq J] in
theorem after_marked (A : Trial J) (k j : ℕ) {f : (A.I → ℝ) → ℝ≥0∞} (hf : Continuous f)
    (ht : ∀ r, f r ≠ ∞) {B : ℝ} (hb : ∀ r, 0 ≤ r → r ≤ 1 → (f r).toReal ≤ B) :
    after A k (fun r => spent A.V 1 r^j * f r) ≤
      ENNReal.ofReal (Real.sqrt (A.time k (j*2)) * Real.sqrt (B * (after A k f).toReal)) := by
  have hc : Continuous fun r => (f r).toReal :=
    ENNReal.continuousOn_toReal.comp_continuous hf ht
  have hd : Continuous fun r => Marks.dose A.V 1 r^j * (f r).toReal :=
    ((Marks.dose_cont A.V 1).pow j).mul hc
  have h₀ : after A k f = ENNReal.ofReal (∫ r, (f r).toReal ∂A.law k) := by
    rw [← after_integral A k hc fun _ _ _ => ENNReal.toReal_nonneg]
    simp only [ENNReal.ofReal_toReal (ht _)]
  have h₁ : after A k (fun r => spent A.V 1 r^j * f r) =
      ENNReal.ofReal (∫ r, Marks.dose A.V 1 r^j * (f r).toReal ∂A.law k) := by
    rw [← after_integral A k hd fun r _ hu =>
      mul_nonneg (pow_nonneg (Marks.dose_nonneg A.positive hu) _) ENNReal.toReal_nonneg]
    refine congrArg (· / _) (Marks.iterate_congr _ _ zero_le_one fun r _ hu =>
      congrArg (Z A.graph r * ·) ?_)
    beta_reduce
    rw [ENNReal.ofReal_mul (pow_nonneg (Marks.dose_nonneg A.positive hu) _),
      ENNReal.ofReal_toReal (ht _),spent_dose A.positive hu]
  have hh := Marks.test A.graph A.ordinary k (J := Fin j) (W := fun _ => A.V) (V := A.V)
    (fun _ => A.positive) (fun _ => le_rfl) Finset.univ hc
    fun r hr hu => ⟨ENNReal.toReal_nonneg,hb r hr hu⟩
  simp only [Marks.total,Finset.prod_const,Finset.card_univ,Fintype.card_fin] at hh
  rw [h₁,h₀,ENNReal.toReal_ofReal (Marks.integral_nonneg _ _ _ fun _ _ _ =>
    ENNReal.toReal_nonneg)]
  exact ENNReal.ofReal_le_ofReal ((le_abs_self _).trans hh)

/-- A bounded deficit which fades after k chains also fades against powers of their time. -/
theorem fade_marked (h : Sequence A l) (k j : ℕ) {f : ∀ i, ((A i).I → ℝ) → ℝ≥0∞}
    (hf : ∀ i, Continuous (f i)) (ht : ∀ i r, f i r ≠ ∞) {B : ℝ}
    (hb : ∀ᶠ i in l, ∀ r, 0 ≤ r → r ≤ 1 → (f i r).toReal ≤ B)
    (hd : Tendsto (fun i => after (A i) k (f i)) l (𝓝 0)) :
    Tendsto (fun i => after (A i) k fun r => spent (A i).V 1 r^j * f i r) l (𝓝 0) := by
  obtain ⟨C,hC⟩ := h.time_bound k (j*2)
  have hr : Tendsto (fun i => (after (A i) k (f i)).toReal) l (𝓝 0) :=
    (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hd
  have hs : Tendsto (fun i => ENNReal.ofReal (Real.sqrt C *
      Real.sqrt (B * (after (A i) k (f i)).toReal))) l (𝓝 0) := by
    have := ENNReal.tendsto_ofReal (((Real.continuous_sqrt.tendsto _).comp
      (hr.const_mul B)).const_mul (Real.sqrt C))
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hs
    (.of_forall fun _ => zero_le) ?_
  filter_upwards [hC,hb] with i hi hu
  refine (after_marked (A i) k j (hf i) (ht i) hu).trans (ENNReal.ofReal_le_ofReal ?_)
  exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hi) (Real.sqrt_nonneg _)

/-- The time moments themselves stay bounded. -/
theorem after_bound (h : Sequence A l) (k j : ℕ) :
    ∃ B : ℝ, ∀ᶠ i in l, after (A i) k (fun r => spent (A i).V 1 r^j) ≤ ENNReal.ofReal B := by
  obtain ⟨C,hC⟩ := h.time_bound k j
  refine ⟨C,hC.mono fun i hi => ?_⟩
  have he : after (A i) k (fun r => spent (A i).V 1 r^j) =
      ENNReal.ofReal ((A i).time k j) := by
    rw [Trial.time,Marks.powerTime,← after_integral (A i) k (f := fun r => Marks.dose (A i).V 1 r^j)
      ((Marks.dose_cont _ 1).pow j)
      fun r _ hu => pow_nonneg (Marks.dose_nonneg (A i).positive hu) _]
    exact congrArg (· / _) (Marks.iterate_congr _ _ zero_le_one fun r _ hu =>
      congrArg (Z (A i).graph r * ·) (spent_dose (A i).positive hu j))
  exact he.trans_le (ENNReal.ofReal_le_ofReal hi)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Site
end
