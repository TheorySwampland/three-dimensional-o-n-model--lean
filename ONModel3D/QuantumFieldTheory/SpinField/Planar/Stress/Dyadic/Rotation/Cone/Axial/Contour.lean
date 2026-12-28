module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Cone.Axial.Holomorphic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Cone.Axial.Angle
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Cone.Tail

/-! Testing a compact set of transverse momenta by a cosine cutoff.
The angular measure uses a quarter turn, so the physical transverse
angle is four times the integration variable. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Cone.Axial

open MeasureTheory Filter Set
open scoped Topology ComplexConjugate

open Diagonal (Table)
open Harmonic (angles)
open scoped ComplexOrder

def cutoff (δ y : ℝ) : ℝ := max 0 (δ - y)

def region (δ : ℝ) : Set ℝ :=
  Icc 0 (2 * Real.pi) ∩ {p | Real.cos p ≤ δ}

theorem cutoff_continuous (δ : ℝ) : Continuous (cutoff δ) := by unfold cutoff; fun_prop

theorem cutoff_nonneg (δ y : ℝ) : 0 ≤ cutoff δ y := le_max_left _ _

theorem region_compact (δ : ℝ) : IsCompact (region δ) :=
  isCompact_Icc.inter_right (isClosed_le Real.continuous_cos continuous_const)

theorem region_subset {δ : ℝ} (hδ : δ < 1) : region δ ⊆ Ioo 0 (2*Real.pi) := by
  rintro p ⟨⟨hl,hr⟩,hc⟩
  change Real.cos p ≤ δ at hc
  refine ⟨hl.lt_of_ne ?_,hr.lt_of_ne ?_⟩
  · intro he
    rw [← he, Real.cos_zero] at hc
    exact hδ.not_ge hc
  intro he
  rw [he, Real.cos_two_pi] at hc
  exact hδ.not_ge hc

theorem angles_support : ∀ᵐ x ∂angles, 4*x ∈ Icc 0 (2*Real.pi) := by
  rw [angles]
  apply Measure.ae_smul_measure
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  obtain ⟨hl,hr⟩ := hx
  rw [Harmonic.period] at hr
  exact ⟨by linarith, by linarith⟩

/-- A common complex neighborhood of an imaginary segment, uniformly
for momenta in the chosen transverse set. -/
def Extends (F : ℝ → ℝ → ℂ) (b : ℝ) (P : Set ℝ) : Prop :=
  ∃ (U : Set ℂ) (G : ℂ → ℝ → ℂ), IsOpen U ∧
    (∀ t ∈ Icc (0:ℝ) b, (t:ℂ) * Complex.I ∈ U) ∧
    ContinuousOn (Function.uncurry G) (U ×ˢ P) ∧
    (∀ p ∈ P, DifferentiableOn ℂ (fun z => G z p) U) ∧
    ∀ᶠ q : ℝ in 𝓝 0, ∀ p ∈ P, G q p = F q p

theorem filtered_extension {c : Table} {b δ : ℝ} (hc : Summable (Function.uncurry c))
    (h : Extends (Diagonal.fourier c) b (region δ)) :
    ∃ (U : Set ℂ) (f : ℂ → ℂ), IsOpen U ∧
      (∀ t ∈ Icc (0:ℝ) b, (t:ℂ)*Complex.I ∈ U) ∧
      DifferentiableOn ℂ f U ∧ ∀ᶠ q : ℝ in 𝓝 0,
        f q = ∑' n, coefficient c (cutoff δ) n * Diagonal.wave n q := by
  obtain ⟨U,G,hu,hs,hc',hd,he⟩ := h
  let H (z : ℂ) (p : ℝ) := (cutoff δ (Real.cos p) : ℂ) * G z p
  have ht : ContinuousOn (Function.uncurry H) (U ×ˢ region δ) :=
    (Complex.continuous_ofReal.comp
      ((cutoff_continuous δ).comp (Real.continuous_cos.comp continuous_snd))).continuousOn.mul hc'
  have hf (p) (hp : p ∈ region δ) : DifferentiableOn ℂ (fun z => H z p) U :=
    (differentiableOn_const _).mul (hd p hp)
  refine ⟨U,_,hu,hs,filtered_integral hu (region_compact δ) ht hf,?_⟩
  filter_upwards [he] with q hq
  rw [← fourier_integral hc (cutoff_continuous δ) q]
  refine integral_congr_ae ?_
  filter_upwards [angles_support] with x hx
  by_cases hp : 4*x ∈ region δ
  · rw [filtered, Set.indicator_of_mem (show x ∈ (fun u : ℝ => 4*u) ⁻¹' region δ from hp)]
    exact congrArg ((cutoff δ (Real.cos (4*x)) : ℂ) * ·) (hq _ hp)
  have ht' : δ < Real.cos (4*x) := lt_of_not_ge fun h => hp ⟨hx,h⟩
  rw [filtered, Set.indicator_of_notMem (show x ∉ (fun u : ℝ => 4*u) ⁻¹' region δ from hp),
    cutoff, max_eq_left (sub_nonpos.mpr ht'.le), Complex.ofReal_zero, zero_mul]

section

variable {K : Type*} [TopologicalSpace K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K] {μ : Measure K} [IsFiniteMeasure μ]

theorem no_mass {f u : K → ℝ} (hf : Continuous f) (hu : Continuous u)
    (h₀ : ∀ x, 0 ≤ f x) (h₁ : ∀ x, 0 ≤ u x)
    (ht : Tendsto (fun n : ℕ => ∫ x, f x * u x ^ n ∂μ) atTop (𝓝 0)) :
    ∀ᵐ x ∂μ, u x < 1 ∨ f x = 0 := by
  let S := {x | 1 ≤ u x}
  have hm : MeasurableSet S := (isClosed_le continuous_const hu).measurableSet
  have hi := (hf.integrable_of_hasCompactSupport (μ := μ) (.of_compactSpace _)).indicator hm
  have hp : 0 ≤ S.indicator f := Set.indicator_nonneg (fun x _ => h₀ x)
  have he : ∫ x, S.indicator f x ∂μ = 0 := by
    refine le_antisymm (ge_of_tendsto ht (Eventually.of_forall fun n => ?_))
      (integral_nonneg hp)
    refine integral_mono hi
      ((hf.mul (hu.pow n)).integrable_of_hasCompactSupport (.of_compactSpace _)) fun x => ?_
    by_cases hx : x ∈ S
    · rw [Set.indicator_of_mem hx]
      exact le_mul_of_one_le_right (h₀ x) (one_le_pow₀ hx)
    rw [Set.indicator_of_notMem hx]
    exact mul_nonneg (h₀ x) (pow_nonneg (h₁ x) _)
  filter_upwards [(integral_eq_zero_iff_of_nonneg hp hi).mp he] with x hx
  rcases lt_or_ge (u x) 1 with h | h
  · exact Or.inl h
  exact Or.inr ((Set.indicator_of_mem (show x ∈ S from h) f).symm.trans hx)

theorem no_mass_exp {f u : K → ℝ} {a : ℕ → ℂ} {b : ℝ}
    (hf : Continuous f) (hu : Continuous u) (h₀ : ∀ x, 0 ≤ f x) (h₁ : ∀ x, 0 ≤ u x)
    (ha : ∀ n, a n = ((∫ x, f x * u x ^ n ∂μ : ℝ) : ℂ))
    (hs : Summable (fun n : ℕ => a n * Complex.exp ((n:ℂ)*b))) :
    ∀ᵐ x ∂μ, u x < Real.exp (-b) ∨ f x = 0 := by
  have ht := Complex.continuous_re.continuousAt.tendsto.comp hs.tendsto_atTop_zero
  have he (n : ℕ) : (a n * Complex.exp ((n:ℂ)*b)).re =
      ∫ x, f x * (u x * Real.exp b) ^ n ∂μ := by
    rw [ha, Complex.exp_natCast_mul, ← Complex.ofReal_exp, ← Complex.ofReal_pow,
      ← Complex.ofReal_mul, Complex.ofReal_re, ← integral_mul_const]
    exact integral_congr_ae (Eventually.of_forall fun x => by simp only [mul_pow, mul_assoc])
  have hz : Tendsto (fun n : ℕ => ∫ x, f x * (u x * Real.exp b) ^ n ∂μ)
      atTop (𝓝 0) := ht.congr he
  have hl := no_mass hf (hu.mul continuous_const) h₀
    (fun x => mul_nonneg (h₁ x) (Real.exp_pos b).le) hz
  filter_upwards [hl] with x hx
  rw [Real.exp_neg, ← one_div, lt_div_iff₀ (Real.exp_pos b)]
  exact hx

end

/-- The extension forces vanishing of the tested density where the
transfer value is at or above the exponential threshold. -/
theorem vanish {K : Type*} [TopologicalSpace K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K] {μ : Measure K} [IsFiniteMeasure μ]
    {f u : K → ℝ} {c : Table} {b δ : ℝ} (hc : Summable (Function.uncurry c))
    (hb : 0 < b) (h : Extends (Diagonal.fourier c) b (region δ))
    (hf : Continuous f) (hu : Continuous u) (h₀ : ∀ x, 0 ≤ f x) (h₁ : ∀ x, 0 ≤ u x)
    (ha : ∀ n : ℕ, coefficient c (cutoff δ) ((n:ℤ)+4) =
      ((∫ x, f x * u x ^ n ∂μ : ℝ) : ℂ)) :
    ∀ᵐ x ∂μ, u x < Real.exp (-b) ∨ f x = 0 := by
  obtain ⟨U,F,hU,hS,hF,he⟩ := filtered_extension hc h
  have hp (n : ℕ) : 0 ≤ coefficient c (cutoff δ) ((n:ℤ)+4) := by
    rw [ha]
    exact Complex.nonneg_iff.mpr ⟨integral_nonneg fun x => mul_nonneg (h₀ x)
      (pow_nonneg (h₁ x) n), rfl⟩
  exact no_mass_exp (a := fun n => coefficient c (cutoff δ) ((n:ℤ)+4)) hf hu h₀ h₁ ha
    (Tail.summable_exp_shift (coefficient_sum hc (cutoff_continuous δ)) hp hb hU hS hF he hb le_rfl)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Cone.Axial
end
