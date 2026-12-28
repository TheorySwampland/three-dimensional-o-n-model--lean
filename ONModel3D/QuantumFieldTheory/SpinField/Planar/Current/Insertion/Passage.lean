module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Insertion.Product

/-! Remove the width on a full product box. Each fixed separated configuration
eventually leaves the close region, while its integral vanishes separately. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Insertion

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Scaling NonGaussian QFTInfra.Field.CorrelationFunction
open Stress.Geometry
open Filter MeasureTheory
open scoped Topology ENNReal ContDiff

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
  {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
  {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ B q : ℝ} {G : Mixed}
  {v : Point 2} {n : ℕ} {L : Set (Point 2)}

private theorem power_sub (hq : 1 ≤ q) (a b : ℝ) :
    ‖a - b‖ₑ ^ q ≤ 2 ^ (q - 1) * (‖a‖ₑ ^ q + ‖b‖ₑ ^ q) :=
  (ENNReal.rpow_le_rpow eNorm_sub_le (zero_le_one.trans hq)).trans
    (ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hq)

theorem box_limit (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hl : IsConformalScalingLimit ν S z μ M W K Δ) (hs : HasPairLimit K G Δ B)
    (hg : ∀ n l, ContDiffOn ℝ ∞ (G n l) {x | Function.Injective x})
    (hv : radius v = 1) (hq : 1 ≤ q) (hq' : q * (2 + Δ) < 3) (hq₂ : 2 * q < 3)
    (hL : volume L ≠ ⊤) (l : Fin n → Fin 2) {h : ℕ → ℝ} (h₀ : ∀ k, 0 < h k)
    (hh : Tendsto h atTop (𝓝 0)) :
    (∀ᶠ k in atTop, ∫⁻ w, ‖pair K Δ B (h k) v w.1 l w.2‖ₑ ^ q ∂boxLaw L n ≠ ⊤) ∧
      ∫⁻ w, ‖flow G v l w.1 w.2‖ₑ ^ q ∂boxLaw L n ≠ ⊤ ∧
      Tendsto (fun k => ∫⁻ w, ‖pair K Δ B (h k) v w.1 l w.2 - flow G v l w.1 w.2‖ₑ ^ q
        ∂boxLaw L n) atTop (𝓝 0) := by
  have hq₀ : 0 < q := zero_lt_one.trans_le hq
  have hΔ : 0 < Δ := one_half_pos.trans hl.lower
  obtain ⟨C₁, hC₁, t, ht, ε, hε, hfar⟩ := far_bound hν hS hl hs hv hq₀.le n
  obtain ⟨C₂, hC₂, hflow⟩ := flow_envelope hν hS hl hs hv hq₀.le n
  obtain ⟨C₃, hC₃, hclose⟩ := close_box hν hS hl B hv hq
    (by nlinarith [hl.upper]) ht.le hL l
  let E (w : Point 2 × Config 2 n) := envelope Δ q w.1 w.2
  have hE : ∫⁻ w, E w ∂boxLaw L n ≠ ⊤ := envelope_box hΔ hq hq' hL n
  have hEm : Measurable E := measurable_joint_envelope Δ q n
  let N (k : ℕ) := closePairs t (h k) n
  have hN (k : ℕ) : MeasurableSet (N k) := closePairs_measurable _ _ _
  let P (k : ℕ) (w : Point 2 × Config 2 n) := pair K Δ B (h k) v w.1 l w.2
  let H (w : Point 2 × Config 2 n) := flow G v l w.1 w.2
  have hPm (k : ℕ) : AEStronglyMeasurable (P k) (boxLaw L n) := by
    rw [boxLaw_eq]
    exact (pair_measurable hl B (h₀ k) hv l).restrict
  have hHm : AEStronglyMeasurable H (boxLaw L n) := by
    rw [boxLaw_eq]
    exact (flow_measurable hg v l).restrict
  let a (k : ℕ) := (N k).indicator fun w => ‖P k w‖ₑ ^ q
  let d (k : ℕ) (w : Point 2 × Config 2 n) :=
    (N k)ᶜ.indicator (fun w => ‖P k w - H w‖ₑ ^ q) w +
      (N k).indicator (fun w => ‖H w‖ₑ ^ q) w
  have hi : ∀ᵐ w ∂boxLaw L n, Function.Injective (Fin.cons w.1 w.2 : Config 2 (n + 1)) :=
    ae_box (ae_injective_cons n)
  have hsmall : ∀ᶠ k in atTop, h k < ε ∧ h k ≤ 1 :=
    (hh.eventually_lt_const hε).and (hh.eventually_le_const one_pos)
  have ham (k : ℕ) : AEMeasurable (a k) (boxLaw L n) :=
    ((hPm k).eNorm.pow_const q).indicator (hN k)
  have hdm (k : ℕ) : AEMeasurable (d k) (boxLaw L n) :=
    ((((hPm k).sub hHm).eNorm.pow_const q).indicator (hN k).compl).add
      ((hHm.eNorm.pow_const q).indicator (hN k))
  have hfar' {k : ℕ} (hk : h k < ε) {w : Point 2 × Config 2 n}
      (hw : Function.Injective (Fin.cons w.1 w.2 : Config 2 (n + 1))) (hc : w ∉ N k) :
      ‖P k w‖ₑ ^ q ≤ C₁ * E w := hfar (h k) (h₀ k) hk w.1 l w.2 hw hc
  have ha : Tendsto (fun k => ∫⁻ w, a k w ∂boxLaw L n) atTop (𝓝 0) := by
    have hp : 0 < 3 - 2 * q := by linarith
    have hr := (Real.continuousAt_rpow_const 0 (3 - 2 * q) (.inr hp.le)).tendsto.comp hh
    rw [Real.zero_rpow hp.ne'] at hr
    have hz := ENNReal.Tendsto.const_mul (ENNReal.tendsto_ofReal hr) (.inr hC₃)
    rw [ENNReal.ofReal_zero, mul_zero] at hz
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hz
      (.of_forall fun _ => zero_le) ?_
    filter_upwards [hsmall] with k hk
    exact hclose (h k) (h₀ k) hk.2
  have hd : Tendsto (fun k => ∫⁻ w, d k w ∂boxLaw L n) atTop (𝓝 0) := by
    let D := 2 ^ (q - 1) * (C₁ + C₂) + C₂
    have hD : D ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.mpr hq) ENNReal.ofNat_ne_top)
      (ENNReal.add_ne_top.mpr ⟨hC₁, hC₂⟩), hC₂⟩
    have hz : Tendsto (fun k => ∫⁻ w, d k w ∂boxLaw L n) atTop
        (𝓝 (∫⁻ _, 0 ∂boxLaw L n)) := by
      refine tendsto_lintegral_filter_of_dominated_convergence' (fun w => D * E w)
        (.of_forall hdm) ?_ ?_ ?_
      · filter_upwards [hsmall] with k hk
        filter_upwards [hi] with w hw
        have h₂ : ‖H w‖ₑ ^ q ≤ C₂ * E w := hflow w.1 l w.2 hw
        by_cases hc : w ∈ N k
        · simp only [d, Set.indicator_of_mem hc,
            Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hc), zero_add]
          exact h₂.trans (mul_le_mul_left le_add_self _)
        · simp only [d, Set.indicator_of_notMem hc,
            Set.indicator_of_mem (Set.mem_compl hc), add_zero]
          refine (power_sub hq _ _).trans ?_
          refine (mul_le_mul_right (add_le_add (hfar' hk.1 hw hc) h₂) _).trans ?_
          rw [← add_mul, ← mul_assoc]
          exact mul_le_mul_left le_self_add _
      · rw [lintegral_const_mul _ hEm]
        exact ENNReal.mul_ne_top hD hE
      · filter_upwards [hi] with w hw
        have hp := (Fin.cons_injective_iff.mp hw).1
        have hr (i : Fin n) : 0 < radius (w.2 i - w.1) :=
          radius_pos (sub_ne_zero.mpr fun he => hp ⟨i, he⟩)
        have hth : Tendsto (fun k => t * h k) atTop (𝓝 0) := by
          simpa using hh.const_mul t
        have hout : ∀ᶠ k in atTop, w ∉ N k := by
          filter_upwards [eventually_all.mpr fun i => hth.eventually_lt_const (hr i)] with k hk
          rintro ⟨i, hi⟩
          exact (hk i).not_gt hi
        have hw₀ : Tendsto h atTop (𝓝[>] 0) :=
          tendsto_nhdsWithin_iff.mpr ⟨hh, .of_forall h₀⟩
        have hl' := (((hs n l v w.1 w.2 hv hw).comp hw₀).sub_const (H w)).eNorm
        rw [show flow G v l w.1 w.2 - H w = 0 from sub_self _, eNorm_zero] at hl'
        have hl'' := hl'.ennrpow_const q
        rw [ENNReal.zero_rpow_of_pos hq₀] at hl''
        refine hl''.congr' ?_
        filter_upwards [hout] with k hk
        simp only [d, Set.indicator_of_notMem hk,
          Set.indicator_of_mem (Set.mem_compl hk), add_zero]
        rfl
    rwa [lintegral_zero] at hz
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [hsmall, ha.eventually_lt_const ENNReal.zero_lt_top] with k hk hak
    refine ((lintegral_mono_ae (g := fun w => a k w + C₁ * E w) ?_).trans_lt ?_).ne
    · filter_upwards [hi] with w hw
      by_cases hc : w ∈ N k
      · simp only [a, Set.indicator_of_mem hc]
        exact le_self_add
      · exact (hfar' hk.1 hw hc).trans le_add_self
    · rw [lintegral_add_left' (ham k), lintegral_const_mul _ hEm]
      exact ENNReal.add_lt_top.mpr ⟨hak, ENNReal.mul_lt_top hC₁.lt_top hE.lt_top⟩
  · refine ((lintegral_mono_ae (hi.mono fun w hw => hflow w.1 l w.2 hw)).trans_lt ?_).ne
    rw [lintegral_const_mul _ hEm]
    exact ENNReal.mul_lt_top hC₂.lt_top hE.lt_top
  · have h2 : (2 : ℝ≥0∞) ^ (q - 1) ≠ ⊤ :=
      ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.mpr hq) ENNReal.ofNat_ne_top
    have hz := ENNReal.Tendsto.const_mul (ha.add hd) (.inr h2)
    rw [add_zero, mul_zero] at hz
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hz
      (fun _ => zero_le) fun k => ?_
    change (∫⁻ w, ‖P k w - H w‖ₑ ^ q ∂boxLaw L n) ≤ _
    rw [← lintegral_add_left' (ham k), ← lintegral_const_mul' _ _ h2]
    refine lintegral_mono fun w => ?_
    by_cases hc : w ∈ N k
    · simp only [a, d, Set.indicator_of_mem hc,
        Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hc), zero_add]
      exact power_sub hq _ _
    · simp only [a, d, Set.indicator_of_notMem hc,
        Set.indicator_of_mem (Set.mem_compl hc), add_zero, zero_add]
      refine le_mul_of_one_le_left zero_le ?_
      simpa using ENNReal.rpow_le_rpow (one_le_two (α := ℝ≥0∞)) (sub_nonneg.mpr hq)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Insertion
end
