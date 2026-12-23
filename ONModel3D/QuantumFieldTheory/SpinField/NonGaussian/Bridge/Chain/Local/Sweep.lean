module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local.Argue

/-! Averages over all sites of a hall. A family of site functions which converges along moving sites converges uniformly on the site window, and its weighted sum tends to the integral of the limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local

open MeasureTheory Filter Set QFTInfra.Foundation Threshold
open _root_.QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Lattice
open Harmonic.Spatial (point)
open scoped Topology
variable {P ι : Type} {U : Ultrafilter ι} {v : ι → ℕ} {ν : ProbabilityMeasure (SpinConfiguration 2)} {η t r δ : ℝ}
  {π : Point 2 → ℝ} {a : P → Point 2 → ℝ} {ψ : ℕ → Point 2 → ℝ} {Λ : ι → Finset Site} {Φ : Point 2 → ℝ}

theorem Cast.compact (C : Cast t r δ π a ψ) : IsCompact (closure (Function.support π)) :=
  (isCompact_closedBall (0:Point 2) r).of_isClosed_subset isClosed_closure (closure_minimal
    (fun Y hY => mem_closedBall_zero_iff.mpr (C.inside Y hY)) Metric.isClosed_closedBall)

theorem Cast.product (C : Cast t r δ π a ψ) (hΦ : ∀ X ∈ closure (Function.support π), ContinuousAt Φ X) :
    Continuous fun X => π X*Φ X := by
  refine continuous_iff_continuousAt.mpr fun X => ?_
  by_cases hX : X ∈ closure (Function.support π)
  · exact C.continuous.continuousAt.mul (hΦ X hX)
  · refine continuousAt_const.congr (f := fun _ => (0:ℝ)) ?_
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hX] with Y hY
    rw [show π Y = 0 from by_contra fun h => hY (subset_closure h),zero_mul]

theorem Cast.integrable (C : Cast t r δ π a ψ) (hΦ : ∀ X ∈ closure (Function.support π), ContinuousAt Φ X) :
    Integrable fun X => π X*Φ X := by
  refine (C.product hΦ).integrable_of_hasCompactSupport (HasCompactSupport.intro (isCompact_closedBall (0:Point 2) r) fun X hX => ?_)
  by_contra hn
  exact hX (mem_closedBall_zero_iff.mpr (C.inside X (left_ne_zero_of_mul hn)))

variable (H : Hall ν U v r δ π a ψ Λ)

theorem Hall.along : Tendsto ((↑) : H.S → ι) H.g U := by
  rw [← H.push]
  exact tendsto_map

theorem Hall.uniform (C : Cast t r δ π a ψ) {f : ∀ i : H.S, ↥(Λ i) → ℝ}
    (hΦ : ∀ X ∈ closure (Function.support π), ContinuousAt Φ X)
    (hf : ∀ (y : ∀ i : H.S, ↥(Λ i)) (X : Point 2), X ∈ closure (Function.support π) → Seen v r δ ψ H.g y X →
      Tendsto (fun i => f i (y i)) H.g (𝓝 (Φ X))) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i : H.S in (H.g : Filter H.S), ∀ x : ↥(Λ i), π (point (v i) x.val) ≠ 0 → |f i x-Φ (point (v i) x.val)| ≤ ε := by
  by_contra hn
  have hn' := Ultrafilter.eventually_not.mpr hn
  have hc (i : H.S) : ∃ y : ↥(Λ i), (¬∀ x : ↥(Λ i), π (point (v i) x.val) ≠ 0 → |f i x-Φ (point (v i) x.val)| ≤ ε) →
      π (point (v i) y.val) ≠ 0 ∧ ε < |f i y-Φ (point (v i) y.val)| := by
    by_cases h : ∀ x : ↥(Λ i), π (point (v i) x.val) ≠ 0 → |f i x-Φ (point (v i) x.val)| ≤ ε
    · exact ⟨(H.stage i).inhabited.some,fun h' => absurd h h'⟩
    · push Not at h
      obtain ⟨x,h₁,h₂⟩ := h
      exact ⟨x,fun _ => ⟨h₁,h₂⟩⟩
  choose y hy using hc
  have hy' := hn'.mono fun i hi => hy i hi
  obtain ⟨X,hX,hl⟩ := isCompact_iff_ultrafilter_le_nhds'.mp C.compact (H.g.map fun i : H.S => point (v i) (y i).val)
    (Filter.mem_map.mpr (hy'.mono fun i hi => subset_closure hi.1))
  have hl' : Tendsto (fun i : H.S => point (v i) (y i).val) H.g (𝓝 X) := hl
  have h₁ := ((hf y X hX (C.seen hX hl')).sub ((hΦ X hX).tendsto.comp hl')).abs
  rw [sub_self,abs_zero] at h₁
  obtain ⟨i,h₂,h₃⟩ := ((h₁.eventually (gt_mem_nhds hε)).and hy').exists
  exact lt_asymm h₂ h₃.2

/-- The weighted sum over all sites converges to the integral of the limit. -/
theorem Hall.sweep (C : Cast t r δ π a ψ) {f : ∀ i : H.S, ↥(Λ i) → ℝ} (hv : Tendsto v U atTop)
    (hΦ : ∀ X ∈ closure (Function.support π), ContinuousAt Φ X) (h₀ : ∀ X ∈ closure (Function.support π), 0 ≤ Φ X)
    (hf : ∀ (y : ∀ i : H.S, ↥(Λ i)) (X : Point 2), X ∈ closure (Function.support π) → Seen v r δ ψ H.g y X →
      Tendsto (fun i => f i (y i)) H.g (𝓝 (Φ X))) :
    Tendsto (fun i : H.S => (∑ x : ↥(Λ i), π (point (v i) x.val)*f i x)/((2:ℝ)^(v i))^3) H.g (𝓝 (∫ X, π X*Φ X)) := by
  have hc := C.product hΦ
  obtain ⟨K,hK⟩ := C.compact.exists_bound_of_continuousOn fun X hX => (hΦ X hX).continuousWithinAt
  have hb : Bump (fun X => π X*Φ X) (H.M*|K|) H.L := by
    have hπ := H.windows.site
    have hs (X : Point 2) (h : π X*Φ X ≠ 0) : X ∈ closure (Function.support π) := subset_closure (left_ne_zero_of_mul h)
    refine ⟨fun X => ?_,fun X => ?_,fun X hX => hπ.support X (left_ne_zero_of_mul hX)⟩ <;> by_cases h : π X*Φ X = 0
    · exact h.ge
    · exact mul_nonneg (C.nonneg X) (h₀ X (hs X h))
    · exact h.le.trans (mul_nonneg hπ.scale_nonneg (abs_nonneg K))
    · exact mul_le_mul (hπ.upper X) ((le_abs_self _).trans ((hK X (hs X h)).trans (le_abs_self K))) (h₀ X (hs X h))
        hπ.scale_nonneg
  have h₁ := (sum_limit (U := U) hv hc hb H.wide).comp H.along
  have h₂ := H.mean.comp H.along
  have h₃ : Tendsto (fun i : H.S => (∑ x : ↥(Λ i), π (point (v i) x.val)*f i x)/((2:ℝ)^(v i))^3 -
      (∑ x : ↥(Λ i), π (point (v i) x.val)*Φ (point (v i) x.val))/((2:ℝ)^(v i))^3) H.g (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    have hI : 0 ≤ ∫ X, π X := integral_nonneg C.nonneg
    filter_upwards [H.uniform C hΦ hf (show 0 < ε/(2*((∫ X, π X)+1)) by positivity),
      h₂.eventually (gt_mem_nhds (lt_add_one _))] with i hi h₄
    have hp : (0:ℝ) < ((2:ℝ)^(v i))^3 := by positivity
    change (∑ x : ↥(Λ i), π (point (v i) x.val))/((2:ℝ)^(v i))^3 < _ at h₄
    rw [Real.dist_eq,sub_zero,← sub_div,← Finset.sum_sub_distrib,abs_div,abs_of_pos hp]
    have h₅ : |∑ x : ↥(Λ i), (π (point (v i) x.val)*f i x-π (point (v i) x.val)*Φ (point (v i) x.val))| ≤
        (∑ x : ↥(Λ i), π (point (v i) x.val))*(ε/(2*((∫ X, π X)+1))) := by
      rw [Finset.sum_mul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
      rw [← mul_sub,abs_mul,abs_of_nonneg (C.nonneg _)]
      by_cases h : π (point (v i) x.val) = 0
      · rw [h,zero_mul,zero_mul]
      · exact mul_le_mul_of_nonneg_left (hi x h) (C.nonneg _)
    refine (div_le_div_of_nonneg_right h₅ hp.le).trans_lt ?_
    rw [mul_div_right_comm]
    refine (mul_le_mul_of_nonneg_right h₄.le (by positivity)).trans_lt ?_
    rw [mul_div_assoc',div_lt_iff₀ (by positivity)]
    nlinarith only [hI,hε]
  have h₄ := h₃.add h₁
  rw [zero_add] at h₄
  exact h₄.congr fun i => sub_add_cancel _ _

/-- The mean of errors which vanish in the average also vanishes against the site window. -/
theorem Hall.vanish {f : ∀ i : H.S, ↥(Λ i) → ℝ} (hf : Tendsto (fun i => ∑ x, (H.stage i).weight x*f i x) H.g (𝓝 0)) :
    Tendsto (fun i : H.S => (∑ x : ↥(Λ i), π (point (v i) x.val)*f i x)/((2:ℝ)^(v i))^3) H.g (𝓝 0) := by
  have h₁ := (H.mean.comp H.along).mul hf
  rw [mul_zero] at h₁
  refine h₁.congr fun i => ?_
  have hs := ((H.room i).weight_pos H.scale).ne'
  change (∑ x : ↥(Λ i), π (point (v i) x.val))/((2:ℝ)^(v i))^3 *
    ∑ x : ↥(Λ i), π (point (v i) x.val)/(∑ y : ↥(Λ i), π (point (v i) y.val))*f i x = _
  simp only [div_mul_eq_mul_div]
  rw [← Finset.sum_div,mul_div_assoc',mul_div_cancel_left₀ _ hs]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local
end
