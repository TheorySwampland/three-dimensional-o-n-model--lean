module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Backward.Double.Bound
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Colour.Hoelder
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Endpoint.Lattice
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cumulant.Start.Mean

/-! The moments of the double labels averaged with the smooth source, and of an outer window,
in the units of the ordinary two-point function. They are cases of the moments of a coloured
window. The Hölder inequality for four far legs follows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Backward.Double

open Filter MeasureTheory Finset
open Duration (Window window)
open Chain (Paint sample sample_apply Moment)
open Tensor (corner point)
open Threshold (BoundaryState)
open Combine (IsShell)
open Ratio (relative relative_pos)
open Ratio.Far (seed)
open QuantumFieldTheory.SpinField.Critical.Charge (coord)
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (Space)
open scoped ComplexConjugate

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}

/-- The coefficients of the complex coordinate of a pair. -/
def frame (i j : Fin N) : Fin N → ℂ := Pi.single i 1 + Pi.single j Complex.I

theorem frame_sum (s : Spin N) : ∑ a, frame i j a * (s.val a : ℂ) = coord i j s := by
  simp [frame, coord, add_mul, sum_add_distrib, Pi.single_apply]

theorem frame_norm (a : Fin N) : ‖frame i j a‖ ≤ 2 := by
  refine (norm_add_le _ _).trans ?_
  have h1 : ‖(Pi.single i (1:ℂ) : Fin N → ℂ) a‖ ≤ 1 := by
    rw [Pi.single_apply]; split_ifs <;> simp
  have h2 : ‖(Pi.single j Complex.I : Fin N → ℂ) a‖ ≤ 1 := by
    rw [Pi.single_apply]; split_ifs <;> simp
  linarith

/-- The continuum window of a lattice window. -/
def lift (R : ℕ) (w : Window) (u : Space) : ℝ := (R:ℝ) ^ 3 * w (corner R u)

theorem sample_lift {R L : ℕ} (hR : 1 ≤ R) {w : Window} (hw : w.support ⊆ box (L * R)) :
    sample R L (lift R w) = w := by
  have hR' : (R:ℝ) ≠ 0 := by positivity
  ext x
  rw [sample_apply]
  split_ifs with hx
  · rw [lift, Chain.corner_point hR]
    field_simp
  · by_contra hne
    exact hx (hw (Finsupp.mem_support_iff.mpr (Ne.symm hne)))

theorem lift_le {R : ℕ} (hR : 1 ≤ R) {w : Window} {H : ℝ} (hw : ∀ x, |w x| ≤ H / (R:ℝ) ^ 3) (u : Space) :
    |lift R w u| ≤ H := by
  have hR' : (0:ℝ) < R := by positivity
  rw [lift, abs_mul, abs_of_pos (by positivity)]
  have := mul_le_mul_of_nonneg_left (hw (corner R u)) (by positivity : (0:ℝ) ≤ (R:ℝ) ^ 3)
  rwa [mul_div_cancel₀ _ (by positivity)] at this

/-- The moments of a bounded window of double labels. -/
theorem moment_double (h : BoundaryState β ν) (hij : i ≠ j) (hm : Moment i j ν) (L n : ℕ) (H : ℝ) :
    ∃ (C : ℝ) (R₀ : ℕ), ∀ R ≥ R₀, ∀ w : Window, w.support ⊆ box (L * R) →
      (∀ x, |w x| ≤ H / (R:ℝ) ^ 3) →
        ∫ σ, ‖w.sum fun x c => (c : ℂ) * coord i j (σ x) ^ 2‖ ^ n ∂ν.toMeasure ≤
          C * double i j ν R ^ n := by
  obtain ⟨C, R₀, hC⟩ := hm L n (max H 4)
  refine ⟨C, max R₀ 1, fun R hR w hw hb => ?_⟩
  have hR1 : 1 ≤ R := (le_max_right _ _).trans hR
  have hd := Growth.double_pos h hij R
  let T : Matrix (Fin N) (Fin N) ℂ := fun a b => frame i j a * frame i j b
  have h1 := hC R ((le_max_left _ _).trans hR) (.tensor T (lift R w)) ⟨by
      ext a b; exact mul_comm _ _, by
      have e : T.trace = ∑ a, frame i j a * frame i j a := rfl
      rw [e]
      simp [frame, mul_add, add_mul, sum_add_distrib, Pi.single_apply, hij, hij.symm]⟩
    ⟨fun a b => by
      rw [show T a b = frame i j a * frame i j b from rfl, norm_mul]
      refine (mul_le_mul (frame_norm a) (frame_norm b) (norm_nonneg _) two_pos.le).trans ?_
      exact (by norm_num : (2:ℝ) * 2 ≤ 4).trans (le_max_right _ _),
      fun u => (lift_le hR1 hb u).trans (le_max_left _ _)⟩
  have h2 (σ : SpinConfiguration N) : ‖(Paint.tensor T (lift R w)).value i j ν L R σ‖ ^ n =
      ‖w.sum fun x c => (c : ℂ) * coord i j (σ x) ^ 2‖ ^ n / double i j ν R ^ n := by
    have h3 (s : Spin N) : (Paint.tensor T (lift R w)).spin s = coord i j s ^ 2 := by
      simp only [Paint.spin, T]
      rw [← frame_sum, sq, sum_mul_sum]
      exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring
    rw [Paint.value]
    simp only [Paint.window, Paint.unit, h3]
    rw [sample_lift hR1 hw, norm_div, Complex.norm_real, Real.norm_of_nonneg hd.le, div_pow]
  simp only [h2] at h1
  rwa [integral_div, div_le_iff₀ (by positivity)] at h1

/-- The moments of a bounded ordinary window. -/
theorem moment_window (h : BoundaryState β ν) (hij : i ≠ j) (hm : Moment i j ν) (L n : ℕ) (H : ℝ) :
    ∃ (C : ℝ) (R₀ : ℕ), ∀ R ≥ R₀, ∀ w : Window, w.support ⊆ box (L * R) →
      (∀ x, |w x| ≤ H / (R:ℝ) ^ 3) →
        ∫ σ, ‖window i j w σ‖ ^ n ∂ν.toMeasure ≤ C * √(axial i j ν R) ^ n := by
  obtain ⟨C, R₀, hC⟩ := hm L n (max H 2)
  refine ⟨|C|, max R₀ 1, fun R hR w hw hb => ?_⟩
  have hR1 : 1 ≤ R := (le_max_right _ _).trans hR
  have hg := Real.sqrt_pos.mpr (Growth.axial_pos h hij R)
  have hu : 0 < √(axial i j ν R) / √2 := div_pos hg (Real.sqrt_pos.mpr two_pos)
  have h1 := hC R ((le_max_left _ _).trans hR) (.leg (frame i j) (lift R w)) trivial
    ⟨fun a => (frame_norm a).trans (le_max_right _ _),
      fun u => (lift_le hR1 hb u).trans (le_max_left _ _)⟩
  have h2 (σ : SpinConfiguration N) : ‖(Paint.leg (frame i j) (lift R w)).value i j ν L R σ‖ ^ n =
      ‖window i j w σ‖ ^ n / (√(axial i j ν R) / √2) ^ n := by
    rw [Paint.value]
    simp only [Paint.window, Paint.unit, Paint.spin, frame_sum]
    rw [sample_lift hR1 hw, norm_div, Complex.norm_real, Real.norm_of_nonneg hu.le, div_pow]
    rfl
  simp only [h2] at h1
  rw [integral_div, div_le_iff₀ (by positivity)] at h1
  refine h1.trans (mul_le_mul (le_abs_self C) (pow_le_pow_left₀ hu.le ?_ n) (by positivity)
    (abs_nonneg _))
  exact div_le_self hg.le (Real.one_le_sqrt.mpr one_le_two)

/-- The Hölder inequality for two inner observables and four far legs. -/
theorem four_legs {E F Z : SpinConfiguration N → ℂ} (hE : Continuous E) (hF : Continuous F)
    (hZ : Continuous Z) : ‖∫ σ, E σ * F σ * conj (Z σ) ^ 4 ∂ν.toMeasure‖ ^ 4 ≤
      (∫ σ, ‖E σ‖ ^ 2 ∂ν.toMeasure) ^ 2 * ((∫ σ, ‖F σ‖ ^ 4 ∂ν.toMeasure) *
        ∫ σ, ‖Z σ‖ ^ 16 ∂ν.toMeasure) := by
  have tame {f : SpinConfiguration N → ℝ} (hf : Continuous f) :
      Deficit.Cumulant.Tame f := by
    obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
    exact ⟨hf.measurable, B, fun σ => hB σ (Set.mem_univ _)⟩
  have h1 := Deficit.Cumulant.Start.cauchy (μ := ν.toMeasure) (f := fun σ => ‖E σ‖)
    (h := fun σ => ‖F σ‖ * ‖Z σ‖ ^ 4) (tame hE.norm) (tame (hF.norm.mul (hZ.norm.pow 4)))
  have h2 := Deficit.Cumulant.Start.cauchy (μ := ν.toMeasure) (f := fun σ => ‖F σ‖ ^ 2)
    (h := fun σ => ‖Z σ‖ ^ 8) (tame (hF.norm.pow 2)) (tame (hZ.norm.pow 8))
  have h3 : ‖∫ σ, E σ * F σ * conj (Z σ) ^ 4 ∂ν.toMeasure‖ ≤
      ∫ σ, ‖E σ‖ * (‖F σ‖ * ‖Z σ‖ ^ 4) ∂ν.toMeasure := by
    refine (norm_integral_le_integral_norm _).trans (le_of_eq (integral_congr_ae (.of_forall fun σ => ?_)))
    simp only [norm_mul, norm_pow, RCLike.norm_conj, mul_assoc]
  have h0 : 0 ≤ ∫ σ, ‖E σ‖ ^ 2 ∂ν.toMeasure := integral_nonneg fun _ => by positivity
  have e1 : ∫ σ, (‖F σ‖ * ‖Z σ‖ ^ 4) ^ 2 ∂ν.toMeasure = ∫ σ, ‖F σ‖ ^ 2 * ‖Z σ‖ ^ 8 ∂ν.toMeasure :=
    integral_congr_ae (.of_forall fun σ => by ring)
  have e2 : ∫ σ, (‖F σ‖ ^ 2) ^ 2 ∂ν.toMeasure = ∫ σ, ‖F σ‖ ^ 4 ∂ν.toMeasure :=
    integral_congr_ae (.of_forall fun σ => by ring)
  have e3 : ∫ σ, (‖Z σ‖ ^ 8) ^ 2 ∂ν.toMeasure = ∫ σ, ‖Z σ‖ ^ 16 ∂ν.toMeasure :=
    integral_congr_ae (.of_forall fun σ => by ring)
  rw [e1] at h1
  rw [e2, e3] at h2
  have h4 : 0 ≤ ∫ σ, ‖F σ‖ ^ 2 * ‖Z σ‖ ^ 8 ∂ν.toMeasure := integral_nonneg fun _ => by positivity
  calc _ = (‖∫ σ, E σ * F σ * conj (Z σ) ^ 4 ∂ν.toMeasure‖ ^ 2) ^ 2 := by ring
    _ ≤ ((∫ σ, ‖E σ‖ ^ 2 ∂ν.toMeasure) * ∫ σ, ‖F σ‖ ^ 2 * ‖Z σ‖ ^ 8 ∂ν.toMeasure) ^ 2 :=
        pow_le_pow_left₀ (sq_nonneg _) ((pow_le_pow_left₀ (norm_nonneg _) h3 2).trans h1) 2
    _ = (∫ σ, ‖E σ‖ ^ 2 ∂ν.toMeasure) ^ 2 * (∫ σ, ‖F σ‖ ^ 2 * ‖Z σ‖ ^ 8 ∂ν.toMeasure) ^ 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h2 (sq_nonneg _)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Backward.Double
end
