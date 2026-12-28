module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.PointSplitting.Strong.Outer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Bounds

/-!
# Strong convergence of one moving lattice pair

The outer part converges under a fixed majorant. The inner part has an
integral of a positive power of the physical length. Together they give
the local convergence with all coincident positions, S21 (6).
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.PointSplitting.Strong

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open QFTInfra.Field.CorrelationFunction
open Stress.Fixed.Gap.Screen.Flow (BoundedPrediction)
open Lattice.Contact (subcritical_exponent strongLimit_of_dominated bondBound vanishing_atBot
  ratio_ne_zero ratio_ne_top ratio_toReal)
open Set
open scoped Topology ENNReal

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
  {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
  {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ B C : ℝ} {G : Mixed} {n : ℕ}
  {a : ℕ → Spacing} {ξ : ℕ → Site}

/-- The part of the pair with a near spin. -/
def inner (ν : ProbabilityMeasure (SpinConfiguration 2)) (z : Spacing → Spacing)
    (a : ℕ → Spacing) (ξ : ℕ → Site) (l : Fin n → Fin 2) (k : ℕ) : Config 2 (n + 1) → ℝ :=
  (nearby n a ξ k).indicator (cell ν z a ξ l k)

theorem inner_measurable (ν : ProbabilityMeasure (SpinConfiguration 2)) (z : Spacing → Spacing)
    (a : ℕ → Spacing) (ξ : ℕ → Site) (l : Fin n → Fin 2) (k : ℕ) :
    Measurable (inner ν z a ξ l k) :=
  (cell_measurable ν z a ξ l k).indicator (nearSet_measurable n 640 _)

/-- Half of the displacement along its unit direction. -/
theorem half_direction (b : Spacing) {η : Site} (h : radius (displacement η) ≠ 0) :
    half b η = (b.val / 2 * radius (displacement η)) • direction η := by
  rw [half, mul_smul, ← displacement_direction η h]

theorem inner_integral (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (hB : SpinPairMeasurement ν K Δ C B G)
    (ha : Vanishing a) (hf : (Probe.pair ξ).Fits a) (l : Fin n → Fin 2)
    {A : Set (Config 2 (n + 1))} (hA : IsCompact A) :
    Tendsto (fun k => ∫⁻ x in A, ‖inner ν z a ξ l k x‖ₑ ^ (12 / 11 : ℝ)) atTop (𝓝 0) := by
  obtain ⟨γ, hγ, hγ'⟩ := exists_between (lt_min h.upper (by linarith : Δ < Δ + 1 / 16))
  have h₃ := hγ'.trans_le (min_le_left _ _)
  have h₄ := hγ'.trans_le (min_le_right _ _)
  have hγ₀ : 0 < γ := (one_half_pos.trans h.lower).trans hγ
  let β := Δ - 1 / 16
  obtain ⟨E, hE, N, hN⟩ := pair_bound hν hS h hB (β := β) (by simp only [β]; linarith [h.lower])
    (by simp only [β]; linarith) hγ n
  obtain ⟨D, hD, hd⟩ := near_integral (γ := γ) (q := 12 / 11) (t := 640) hγ₀ (by norm_num)
    (by linarith) (by norm_num) hA
  let θ : ℝ := (2 * β - 2) * (12 / 11) + (3 - 12 / 11 * (2 * γ))
  have hθ : 0 < θ := by
    simp only [θ, β]
    linarith
  have hl := length_zero ha hf
  have hz : Tendsto (fun k => D * (ENNReal.ofReal E ^ (12 / 11 : ℝ) *
      ENNReal.ofReal (length (a k) (ξ k) ^ θ))) atTop (𝓝 0) := by
    have hp := (hl.rpow_const (p := θ) (.inr hθ.le))
    rw [Real.zero_rpow hθ.ne'] at hp
    have ho := ENNReal.tendsto_ofReal hp
    rw [ENNReal.ofReal_zero] at ho
    have hc₁ : ENNReal.ofReal E ^ (12 / 11 : ℝ) ≠ ⊤ :=
      ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top
    have h₁ := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal E ^ (12 / 11 : ℝ)) ho (.inr hc₁)
    rw [mul_zero] at h₁
    have h₂ := ENNReal.Tendsto.const_mul (a := D) h₁ (.inr hD)
    rwa [mul_zero] at h₂
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hz
    (.of_forall fun _ => zero_le) ?_
  filter_upwards [(vanishing_atBot ha).eventually hN, (reach_atTop hf.1).eventually_ge_atTop N,
    hl.eventually_le_const one_pos, hf.1.eventually_gt_atTop 0,
    (reach_atTop hf.1).eventually_ge_atTop 1] with k hk h₁ h₂ hr hm
  let R := length (a k) (ξ k)
  have hR : 0 < R := mul_pos (a k).property (Nat.cast_pos.mpr hm)
  let c : ℝ≥0∞ := ENNReal.ofReal (E * R ^ (2 * β - 2)) ^ (12 / 11 : ℝ)
  have hc : c ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top
  have hs : 0 < (a k).val / 2 * radius (displacement (ξ k)) :=
    mul_pos (half_pos (a k).property) hr
  have he := half_direction (a k) hr.ne'
  have hi := hd R hR h₂ _ (direction (ξ k)) hs (direction_radius hr.ne') c hc
    (fun x => ‖cell ν z a ξ l k x‖ₑ ^ (12 / 11 : ℝ)) (fun x hx => by
      rw [← he] at hx ⊢
      have hb := hk k ξ h₁ h₂ l x hx
      rw [← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
        ← ENNReal.ofReal_mul (mul_nonneg hE.le (Real.rpow_nonneg hR.le _))]
      refine ENNReal.rpow_le_rpow ?_ (by norm_num)
      rw [Real.eNorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal hb)
  have hind (x : Config 2 (n + 1)) : ‖inner ν z a ξ l k x‖ₑ ^ (12 / 11 : ℝ) =
      (nearSet n 640 R).indicator (fun x => ‖cell ν z a ξ l k x‖ₑ ^ (12 / 11 : ℝ)) x := by
    by_cases hx : x ∈ nearSet n 640 R
    · rw [indicator_of_mem hx]
      exact congrArg (‖·‖ₑ ^ (12 / 11 : ℝ)) (indicator_of_mem hx _)
    · rw [indicator_of_notMem hx, inner, nearby, indicator_of_notMem hx, eNorm_zero,
        ENNReal.zero_rpow_of_pos (by norm_num)]
  simp only [hind]
  refine hi.trans_eq ?_
  congr 1
  simp only [c]
  rw [ENNReal.ofReal_mul hE.le, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), mul_assoc,
    ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hR.le _) (by norm_num),
    ← ENNReal.ofReal_mul (Real.rpow_nonneg (Real.rpow_nonneg hR.le _) _), ← Real.rpow_mul hR.le,
    ← Real.rpow_add hR]

/-- One moving lattice pair recovers the current on overlapping windows. -/
theorem pair_strongLimit (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : BoundedTwist)
    (hB : SpinPairMeasurement ν K Δ C B G)
    (hs : HasLatticeCorrelations ν (Current.observable z) G)
    (hc : ScalarCurrentKernel.IsConformal G (fun _ => Δ)) (hr : Replaces ν)
    (ha : Vanishing a) (hf : (Probe.pair ξ).Fits a) (l : Fin n → Fin 2) :
    StrongLimit (cell ν z a ξ l) (fun k => density G l ((Probe.pair ξ).polarization k)) := by
  obtain ⟨γ, hγ, hγ'⟩ := exists_between h.upper
  have hγ₀ : 0 ≤ γ := by linarith [h.lower]
  have hb : BoundedPrediction :=
    (Stress.Fixed.Gap.Screen.Period.boundedMirror hν ht).predictions hν ht
  have hm : HasMixedLimit ν z G := hasMixedLimit hν ht hb
    (Stress.Fixed.Construction.spin_of_twist hν hS h ht) hr hs hc
  have hout := strongLimit_of_dominated (subcritical_exponent hγ₀ hγ' n)
    (fun k => ((cell_measurable ν z a ξ l k).indicator
      (nearSet_measurable n 640 _).compl).aestronglyMeasurable)
    (fun k => density_measurable hs hc.conserved ha l ((Probe.pair ξ).polarization k))
    (outer_dominated hν hS h ht hB hr hγ (hγ'.trans (by norm_num)) ha hf l)
    (density_dominated (bondBound hν hS h ht hγ (hγ'.trans (by norm_num))) hγ₀ hs hc.conserved ha l
      fun k i => polarization_le k (.pair ξ) i)
    (fun x hx => outer_pointwise hm ha hf l hx)
  intro A hA ρ
  obtain ⟨h₁, h₂⟩ := hout A hA
  have hi := inner_integral hν hS h hB ha hf l hA
  have hmeas (k : ℕ) : AEStronglyMeasurable (inner ν z a ξ l k) ρ :=
    (inner_measurable ν z a ξ l k).aestronglyMeasurable
  have hn : Tendsto (fun k => eLpNorm (inner ν z a ξ l k) (12 / 11) ρ) atTop (𝓝 0) := by
    simp only [eLpNorm_eq_lintegral_rpow_eNorm_toReal ratio_ne_zero ratio_ne_top (hmeas _),
      ratio_toReal]
    simpa only [ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / (12 / 11))]
      using hi.ennrpow_const (1 / (12 / 11))
  have he (k : ℕ) : cell ν z a ξ l k =
      (nearby n a ξ k)ᶜ.indicator (cell ν z a ξ l k) + inner ν z a ξ l k :=
    (indicator_compl_add_self (nearby n a ξ k) (cell ν z a ξ l k)).symm
  refine ⟨?_, ?_⟩
  · filter_upwards [h₁, hn.eventually_lt_const ENNReal.zero_lt_top] with k hk hk'
    refine ⟨?_, hk.2⟩
    rw [he k]
    exact hk.1.add hk'
  · have hz := h₂.add hn
    rw [add_zero] at hz
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hz
      (.of_forall fun _ => zero_le) ?_
    filter_upwards [h₁] with k hk
    have hd : cell ν z a ξ l k - density G l ((Probe.pair ξ).polarization k) =
        ((nearby n a ξ k)ᶜ.indicator (cell ν z a ξ l k) -
          density G l ((Probe.pair ξ).polarization k)) + inner ν z a ξ l k := by
      conv_lhs => rw [he k]
      abel
    rw [hd]
    exact eLpNorm_add_le (by
      rw [ENNReal.le_div_iff_mul_le (by norm_num) (by norm_num)]
      norm_num)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.PointSplitting.Strong
end
