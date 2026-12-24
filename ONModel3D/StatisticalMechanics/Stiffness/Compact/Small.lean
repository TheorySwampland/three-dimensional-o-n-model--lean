module

public import ONModel3D.StatisticalMechanics.Stiffness.Compact.Path
public import ONModel3D.StatisticalMechanics.Stiffness.Compact.Trace

/-! The slopes of a random array with an energy of the order of the scale. The
conductances may be small with small probability. The mean slope on any family
of bonds is then small compared with the size of a box,
continuity/macro-potential.md (3).  -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Compact

open Filter MeasureTheory
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
open scoped Topology

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {m : ℕ → ℝ} {C : ℝ} {R : ℕ}
  {U : Site → Ω → ℝ} {c : LatticeBond → Ω → ℝ}

/-- An array with bounded moments and an energy at most C R for the conductances c. -/
structure Rough (μ : Measure Ω) (m : ℕ → ℝ) (C : ℝ) (R : ℕ) (U : Site → Ω → ℝ)
    (c : LatticeBond → Ω → ℝ) : Prop where
  field : ∀ x, Moderate μ m (U x)
  energy : ∀ F : Finset LatticeBond,
    ∑ e ∈ F, ∫ ω, c e ω * (U (target e) ω - U e.1 ω) ^ 2 ∂μ ≤ C * R

/-- Conductances with bounded moments, which are positive with a uniform rate. -/
structure Elliptic (μ : Measure Ω) (m : ℕ → ℝ) (c : LatticeBond → Ω → ℝ) : Prop where
  moderate : ∀ e, Moderate μ m (c e)
  nonneg : ∀ e, ∀ᵐ ω ∂μ, 0 ≤ c e ω
  tail : ∀ η : ℝ, 0 < η → ∃ t : ℝ, 0 < t ∧ ∀ e, μ.real {ω | c e ω ≤ t} ≤ η

/-- The part of an expectation on an event of small probability. -/
theorem integral_indicator_le [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : Moderate μ m f) {A : Set Ω}
    (hA : NullMeasurableSet A μ) {p : ℝ} (hp : μ.real A ≤ p) :
    ∫ ω, A.indicator (fun ω => |f ω|) ω ∂μ ≤ √p * √(m 2) := by
  have e1 (ω : Ω) : (A.indicator (fun _ => (1:ℝ)) ω) ^ 2 = A.indicator (fun _ => (1:ℝ)) ω := by
    by_cases h : ω ∈ A <;> simp [h]
  have e2 (ω : Ω) : |A.indicator (fun _ => (1:ℝ)) ω * f ω| = A.indicator (fun ω => |f ω|) ω := by
    by_cases h : ω ∈ A <;> simp [h]
  have e3 : ∫ ω, A.indicator (fun _ => (1:ℝ)) ω ∂μ = μ.real A := by
    rw [integral_indicator₀ hA, setIntegral_const, smul_eq_mul, mul_one]
  have h1 : MemLp (A.indicator fun _ => (1:ℝ)) 2 μ :=
    (memLp_two_iff_integrable_sq (aestronglyMeasurable_const.indicator₀ hA)).mpr
      (by simpa only [e1] using (integrable_const (1:ℝ)).indicator₀ hA)
  have h := integral_mul_le h1 hf.memLp_two
  simp only [e1, e2, e3] at h
  exact h.trans (mul_le_mul (Real.sqrt_le_sqrt hp) (Real.sqrt_le_sqrt hf.integral_sq)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

theorem Rough.slope_sq_le [IsProbabilityMeasure μ] (h : Rough μ m C R U c) {m' : ℕ → ℝ}
    (hc : Elliptic μ m' c) {t p : ℝ} (ht : 0 < t) (hp : ∀ e, μ.real {ω | c e ω ≤ t} ≤ p)
    (F : Finset LatticeBond) :
    ∑ e ∈ F, ∫ ω, (U (target e) ω - U e.1 ω) ^ 2 ∂μ ≤
      C * R / t + F.card * (√p * √(twice m 4 + twice m 4)) := by
  have hd (e : LatticeBond) : Moderate μ (twice m) fun ω => U (target e) ω - U e.1 ω :=
    (h.field _).sub (h.field _)
  have hA (e : LatticeBond) : NullMeasurableSet {ω | c e ω ≤ t} μ :=
    nullMeasurableSet_le (hc.moderate e).measurable.aemeasurable aemeasurable_const
  have hi (e : LatticeBond) : Integrable (fun ω => c e ω * (U (target e) ω - U e.1 ω) ^ 2) μ := by
    refine ((hc.moderate e).mul ((hd e).mul (hd e))).integrable_one.congr (.of_forall fun ω => ?_)
    change _ * (_ * _) = _ * _ ^ 2
    rw [sq]
  have hj (e : LatticeBond) : Integrable ({ω | c e ω ≤ t}.indicator fun ω =>
      |(U (target e) ω - U e.1 ω) * (U (target e) ω - U e.1 ω)|) μ :=
    ((hd e).mul (hd e)).integrable_one.abs.indicator₀ (hA e)
  have key (e : LatticeBond) : ∫ ω, (U (target e) ω - U e.1 ω) ^ 2 ∂μ ≤
      (∫ ω, c e ω * (U (target e) ω - U e.1 ω) ^ 2 ∂μ) / t +
        √p * √(twice m 4 + twice m 4) := by
    refine le_trans ?_ (add_le_add le_rfl (integral_indicator_le ((hd e).mul (hd e)) (hA e) (hp e)))
    rw [← integral_div, ← integral_add ((hi e).div_const t) (hj e)]
    refine integral_mono_ae (hd e).memLp_two.integrable_sq (((hi e).div_const t).add (hj e)) ?_
    filter_upwards [hc.nonneg e] with ω h0
    by_cases hω : c e ω ≤ t
    · rw [Set.indicator_of_mem (show ω ∈ {ω | c e ω ≤ t} from hω), abs_mul_self, ← sq]
      exact le_add_of_nonneg_left (by positivity)
    · rw [Set.indicator_of_notMem (show ω ∉ {ω | c e ω ≤ t} from hω), add_zero, le_div_iff₀ ht,
        mul_comm]
      exact mul_le_mul_of_nonneg_right (not_le.mp hω).le (sq_nonneg _)
  refine (Finset.sum_le_sum fun e _ => key e).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_const, nsmul_eq_mul]
  exact add_le_add (div_le_div_of_nonneg_right (h.energy F) ht.le) le_rfl

/-- The mean increments for a fixed displacement are small at large scales. -/
theorem exists_shift_small [IsProbabilityMeasure μ] {m' : ℕ → ℝ} (hc : Elliptic μ m' c) (m : ℕ → ℝ)
    (C b : ℝ) (hb : 0 ≤ b) (k : Site) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ R : ℕ in atTop, ∀ U : Site → Ω → ℝ, Rough μ m C R U c → ∀ Q : Finset Site,
      (Q.card : ℝ) ≤ b * R ^ 3 →
        ∑ x ∈ Q, ∫ ω, |U (x + k) ω - U x ω| ∂μ ≤ η * R ^ 3 := by
  let L : ℝ := ∑ i, |(k i : ℝ)|
  have hL : 0 ≤ L := Finset.sum_nonneg fun _ _ => abs_nonneg _
  let T := √(twice m 4 + twice m 4)
  have hT : 0 ≤ T := Real.sqrt_nonneg _
  let δ := η / (L + 1)
  have hδ : 0 < δ := by positivity
  let p := (δ ^ 2 / (2 * (b ^ 2 * T + 1))) ^ 2
  have hp0 : 0 < p := by positivity
  obtain ⟨t, ht, hp⟩ := hc.tail p hp0
  have hsp : √p = δ ^ 2 / (2 * (b ^ 2 * T + 1)) := Real.sqrt_sq (by positivity)
  have hp2 : b ^ 2 * (√p * T) ≤ δ ^ 2 / 2 := by
    rw [hsp]
    have : b ^ 2 * T ≤ b ^ 2 * T + 1 := by linarith
    calc b ^ 2 * (δ ^ 2 / (2 * (b ^ 2 * T + 1)) * T) =
        (b ^ 2 * T) / (b ^ 2 * T + 1) * (δ ^ 2 / 2) := by field_simp
      _ ≤ 1 * (δ ^ 2 / 2) := mul_le_mul_of_nonneg_right
          ((div_le_one (by positivity)).mpr this) (by positivity)
      _ = _ := one_mul _
  have hlim : Tendsto (fun R : ℕ => b * C / t * ((R:ℝ) ^ 2)⁻¹) atTop (𝓝 (b * C / t * 0)) :=
    ((tendsto_pow_atTop two_ne_zero).comp tendsto_natCast_atTop_atTop).inv_tendsto_atTop.const_mul _
  rw [mul_zero] at hlim
  filter_upwards [hlim.eventually_le_const (by positivity : 0 < δ ^ 2 / 2), eventually_ge_atTop 1]
    with R hR hR1 U hU Q hQ
  have hR0 : (0:ℝ) < R := by exact_mod_cast hR1
  have hB (F : Finset LatticeBond) (hF : F.card ≤ Q.card) :
      ∑ e ∈ F, ∫ ω, |U (target e) ω - U e.1 ω| ∂μ ≤ δ * R ^ 3 := by
    have hF' : (F.card : ℝ) ≤ b * R ^ 3 := (Nat.cast_le.mpr hF).trans hQ
    have h1 := sum_integral_mul_le F (f := fun _ _ => 1)
      (g := fun e ω => U (target e) ω - U e.1 ω) (A := b * R ^ 3)
      (B := C * R / t + b * R ^ 3 * (√p * T)) (fun _ _ => memLp_const 1)
      (fun e _ => ((hU.field _).sub (hU.field _)).memLp_two) (by simpa using hF')
      ((hU.slope_sq_le hc ht hp F).trans (add_le_add le_rfl
        (mul_le_mul_of_nonneg_right hF' (by positivity))))
    simp only [one_mul] at h1
    refine h1.trans (sqrt_mul_sqrt_le (by positivity) (by positivity) ?_)
    calc b * R ^ 3 * (C * R / t + b * R ^ 3 * (√p * T)) =
        (b * C / t * ((R:ℝ) ^ 2)⁻¹ + b ^ 2 * (√p * T)) * R ^ 6 := by field_simp
      _ ≤ (δ ^ 2 / 2 + δ ^ 2 / 2) * R ^ 6 := by gcongr
      _ = _ := by ring
  refine (shift_le (fun x => (hU.field x).integrable_one) hB k Q le_rfl).trans ?_
  calc L * (δ * R ^ 3) ≤ (L + 1) * (δ * R ^ 3) := by gcongr; linarith
    _ = _ := by
      change (L + 1) * (η / (L + 1) * R ^ 3) = _
      field_simp

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Compact
end
