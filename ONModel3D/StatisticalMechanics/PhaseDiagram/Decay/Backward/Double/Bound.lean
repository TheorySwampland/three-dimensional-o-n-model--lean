module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Backward.Double.Mass

/-! The response of a smooth probability, the replacement and the moments of the second charge
in the form of combinations of double labels and squares of smoothed labels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Backward.Double

open MeasureTheory Finset
open Duration (Window window unit unit_nonneg window_unit)
open Ratio (relative IsSource)
open Ratio.Trace (slide slide_apply window_map)
open Ratio.Far (seed)
open Threshold (BoundaryState)
open Decay.Graph.State (mass two)
open QuantumFieldTheory.SpinField.Critical.Charge (coord)
open scoped ComplexConjugate

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)} {W : Window}

/-- The response of a window is the combination of the responses of its sites. -/
theorem two_window (W f : Window) :
    two i j ν f W = ∑ y ∈ f.support, f y * two i j ν (unit y) W := by
  have h1 : f = ∑ y ∈ f.support, f y • unit y := by
    conv_lhs => rw [← Finsupp.sum_single f]
    rw [Finsupp.sum]
    refine sum_congr rfl fun y _ => ?_
    rw [unit, Finsupp.smul_single, smul_eq_mul, mul_one]
  have h2 (g : Window) : two i j ν g W = massMap i j ν W 0 g := by
    rw [massMap_apply, Multiset.cons_zero, mass_one]
  rw [h2, h1, map_sum]
  conv_rhs => rw [← h1]
  refine sum_congr rfl fun y hy => ?_
  rw [map_smul, smul_eq_mul, h2]

/-- The response of a probability is close to one if the responses of its sites are. -/
theorem two_source {f : Window} {r : ℕ} (hf : IsSource f r) {η : ℝ}
    (h : ∀ y ∈ f.support, |two i j ν (unit y) W - 1| ≤ η) : |two i j ν f W - 1| ≤ η := by
  have h1 : ∑ y ∈ f.support, f y = 1 := hf.total
  rw [two_window]
  have h2 : ∑ y ∈ f.support, f y * two i j ν (unit y) W - 1 =
      ∑ y ∈ f.support, f y * (two i j ν (unit y) W - 1) := by
    rw [← h1, ← sum_sub_distrib]
    simp only [h1]
    exact sum_congr rfl fun y _ => by ring
  rw [h2]
  calc _ ≤ ∑ y ∈ f.support, f y * η := by
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y hy => ?_)
        rw [abs_mul, abs_of_nonneg (hf.nonneg y)]
        exact mul_le_mul_of_nonneg_left (h y hy) (hf.nonneg y)
    _ = η := by rw [← sum_mul, h1, one_mul]

/-- A translate of a window, read site by site. -/
theorem window_slide {φ : Window} {r : ℕ} (hφ : φ.support ⊆ box r) (x : Site)
    (σ : SpinConfiguration N) :
    window i j (slide x φ) σ = ∑ y ∈ box r, (φ y : ℂ) * coord i j (σ (x + y)) := by
  rw [slide, ← window_map]
  rw [Duration.window, Finsupp.sum]
  refine (sum_subset hφ fun y _ hy => ?_).trans (sum_congr rfl fun y _ => ?_)
  · rw [Finsupp.notMem_support_iff.mp hy]
    simp
  · simp [add_comm]

/-- The replacement as the square norm of a combination. -/
theorem replace_charged {φ : Window} {r R : ℕ} (hφ : φ.support ⊆ box r) (s : Window) {c : ℝ}
    (hc : c ≠ 0) (σ : SpinConfiguration N) :
    (∑ x ∈ box R, (s x : ℂ) * (coord i j (σ x) ^ 2 / (c : ℂ) -
        (∑ y ∈ box r, (φ y : ℂ) * coord i j (σ (x + y))) ^ 2)) =
      charged i j (box R) (fun x => ((s x / c : ℝ) : ℂ)) (fun x => ((-s x : ℝ) : ℂ)) φ σ := by
  rw [charged]
  refine sum_congr rfl fun x _ => ?_
  rw [window_slide hφ]
  have hc' : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc
  push_cast
  field_simp
  ring

/-- The fourth moment of the combination of double labels with the smooth source. -/
theorem fourth_double (h : BoundaryState β ν) (hij : i ≠ j) {C₀ : ℝ} {B₀ : ℕ} {m : ℕ}
    (hd : Duration.DoubleMoment i j ν C₀ B₀ (2 ^ m)) (φ : Window) :
    ∫ σ, ‖charged i j (box (2 ^ m)) (fun x => ((seed (2 ^ m) x / relative i j ν m : ℝ) : ℂ)) 0 φ σ‖ ^ 4
        ∂ν.toMeasure ≤ (C₀ * 2 ^ B₀) ^ 4 * (128 * axial i j ν (2 ^ m) ^ 2) ^ 2 := by
  set R := 2 ^ m
  set c := relative i j ν m
  have hc : 0 < c := div_pos (Growth.double_pos h hij _)
    (mul_pos (Real.sqrt_pos.mpr two_pos) (Growth.axial_pos h hij _))
  have he (σ : SpinConfiguration N) : charged i j (box R) (fun x => ((seed R x / c : ℝ) : ℂ)) 0 φ σ =
      ∑ x ∈ box R, ((seed R x / c : ℝ) : ℂ) * coord i j (σ x) ^ 2 := by
    simp [charged]
  simp only [he]
  have h1 := hd (fun x => ((seed R x / c : ℝ) : ℂ)) 2 (by norm_num)
  refine h1.trans ?_
  have hR : (1 : ℝ) ≤ R := by exact_mod_cast Nat.one_le_two_pow
  have h2 : ∑ x ∈ box R, ‖(((seed R x / c : ℝ)) : ℂ)‖ ^ 2 ≤ 64 / ((R : ℝ) ^ 3 * c ^ 2) := by
    have h3 (x : Site) : ‖(((seed R x / c : ℝ)) : ℂ)‖ ^ 2 ≤ seed R x * (64 / ((R : ℝ) ^ 3 * c ^ 2)) := by
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow]
      have h4 := Ratio.Far.seed_le R x
      have h5 := Ratio.Far.seed_nonneg R x
      rw [div_le_iff₀ (by positivity)]
      have : seed R x ^ 2 * ((R : ℝ) ^ 3 * c ^ 2) ≤ seed R x * 64 * c ^ 2 := by
        have h6 := mul_le_mul_of_nonneg_left h4 h5
        have h7 := mul_le_mul_of_nonneg_right h6 (sq_nonneg c)
        calc _ = seed R x * (seed R x * (R : ℝ) ^ 3) * c ^ 2 := by ring
          _ ≤ _ := h7
      calc seed R x ^ 2 = seed R x ^ 2 * ((R : ℝ) ^ 3 * c ^ 2) / ((R : ℝ) ^ 3 * c ^ 2) := by
            field_simp
        _ ≤ seed R x * 64 * c ^ 2 / ((R : ℝ) ^ 3 * c ^ 2) :=
            div_le_div_of_nonneg_right this (by positivity)
        _ = _ := by field_simp
    refine (sum_le_sum fun x _ => h3 x).trans ?_
    rw [← sum_mul, Ratio.Far.sum_seed le_rfl, one_mul]
  have h6 := Backward.double_relative h hij m
  have h7 : (R : ℝ) ^ 3 * double i j ν R ^ 2 * ∑ x ∈ box R, ‖(((seed R x / c : ℝ)) : ℂ)‖ ^ 2 ≤
      128 * axial i j ν R ^ 2 := by
    calc _ ≤ (R : ℝ) ^ 3 * double i j ν R ^ 2 * (64 / ((R : ℝ) ^ 3 * c ^ 2)) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = _ := by
          rw [show (R : ℕ) = 2 ^ m from rfl] at *
          rw [h6]
          field_simp
          ring
  have h8 : 0 ≤ (R : ℝ) ^ 3 * double i j ν R ^ 2 * ∑ x ∈ box R, ‖(((seed R x / c : ℝ)) : ℂ)‖ ^ 2 := by
    positivity
  have h9 : (C₀ * ((2 : ℕ) : ℝ) ^ B₀) ^ (2 * 2) = (C₀ * 2 ^ B₀) ^ 4 := by norm_num
  rw [h9]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h8 h7 2) (by positivity)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Backward.Double
end
