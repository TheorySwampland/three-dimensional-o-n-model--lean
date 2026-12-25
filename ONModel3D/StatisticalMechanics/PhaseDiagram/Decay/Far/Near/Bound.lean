module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Near.Price
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Triangle.Flux
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Shell
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Third.Decay

/-! A local observable of charge one against one spin, without a projection to the even part:
the three bounds of non-gaussianity/arrival/flux.md (1), the same bounds for the ordinary
charge, and the size of the reading by the Laplace window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Near

open Finset MeasureTheory
open Duration (Window window unit window_unit two)
open Infrared (step)
open Radial (rad lap excess shell)
open Ratio (IsLocal against sixfold wave continuous_window)
open Energy
open QuantumFieldTheory.SpinField
open QuantumFieldTheory.SpinField.Critical.Charge (coord)
open scoped ComplexConjugate

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)} {β : ℝ}
  {U : SpinConfiguration N → ℂ} {r : ℕ}

theorem against_unit (hs : Critical.IsSpinSymmetric ν) (hij : i ≠ j) (hU : IsLocal i j U r)
    (x : Site) : against i j ν U (unit x) =
      lag ν.toMeasure (part U 0) (part (spin i j) 0) x +
        lag ν.toMeasure (part U 1) (part (spin i j) 1) x := by
  have h1 := mean_cross hs hij hU (spin_local (i := i) (j := j) r) x
  simp only [cross, Fin.sum_univ_two] at h1
  refine Eq.trans ?_ h1
  rw [against]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  simp [spin, QFTInfra.LatticeMaximalCorrelation.translate]

/-- A window reads an observable through its values on the sites. -/
theorem against_sum (hU : Continuous U) (w : Window) :
    against i j ν U w = w.sum fun x c => c * against i j ν U (unit x) := by
  have hc (x : Site) : Continuous fun σ => (U σ * conj (window i j (unit x) σ)).re :=
    Complex.continuous_re.comp (hU.mul (Complex.continuous_conj.comp (continuous_window i j _)))
  simp only [against, Finsupp.sum, ← integral_const_mul]
  rw [← integral_finsetSum _ fun x _ => ((hc x).integrable_of_hasCompactSupport
    (.of_compactSpace _)).const_mul _]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  simp only [window_unit]
  simp only [window, Finsupp.sum, map_sum, mul_sum, Complex.re_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [map_mul, Complex.conj_ofReal, mul_left_comm, Complex.re_ofReal_mul]

theorem against_charge (h : Threshold.BoundaryState β ν) (x : Site) :
    against i j ν (window i j (unit 0)) (unit x) = charge i j 1 ν x := by
  rw [Triangle.against_source, Duration.two_unit h, sub_zero]

/-- The three bounds for an observable of a box of radius `2 ^ m`. -/
theorem exists_bound (h : Threshold.BoundaryState β ν) (hij : i ≠ j) :
    ∃ C : ℝ, 0 < C ∧ ∀ (U : SpinConfiguration N → ℂ) (m : ℕ), IsLocal i j U (2 ^ m) →
      ∀ x : Site, 2 ^ (m + 3) ≤ rad x → 64 ≤ rad x →
        |against i j ν U (unit x)| ≤ C * √(sixfold ν U (2 ^ (m + 2))) / rad x ∧
        (∀ k, |against i j ν U (unit (x + step k)) - against i j ν U (unit x)| ≤
          C * √(sixfold ν U (2 ^ (m + 2))) / (rad x : ℝ) ^ 2) ∧
        ∀ n, x ∈ shell n → |lap (fun x => against i j ν U (unit x)) x| ≤
          C * √(sixfold ν U (2 ^ (m + 2))) * √(excess (charge i j 1 ν) n) / (rad x : ℝ) ^ 3 := by
  obtain ⟨_, hs, _⟩ := Current.signed h
  obtain ⟨C, hC, hb⟩ := exists_part h hij
  refine ⟨16 * C, by positivity, fun U m hU x hx h64 => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hb U m hU 0 x hx h64
  obtain ⟨g1, g2, g3⟩ := hb U m hU 1 x hx h64
  have ht : (0:ℝ) < rad x := by exact_mod_cast (by omega : 0 < rad x)
  set B := √(sixfold ν U (2 ^ (m + 2)))
  have hB : 0 ≤ B := Real.sqrt_nonneg _
  have hsum (s : ℝ) (hs : 0 < s) : C * B / s + C * B / s ≤ 16 * C * B / s := by
    rw [← add_div]
    refine div_le_div_of_nonneg_right ?_ hs.le
    nlinarith [mul_nonneg hC.le hB]
  simp only [against_unit hs hij hU]
  refine ⟨((abs_add_le _ _).trans (add_le_add h1 g1)).trans (hsum _ ht), fun k => ?_, fun n hn => ?_⟩
  · refine le_trans ?_ ((add_le_add (h2 k) (g2 k)).trans (hsum _ (by positivity)))
    refine le_trans (le_of_eq ?_) (abs_add_le _ _)
    congr 1
    ring
  · rw [lap_add]
    refine ((abs_add_le _ _).trans (add_le_add (h3 n hn) (g3 n hn))).trans ?_
    have hr : (rad x : ℝ) ^ 3 ≤ 8 * 8 ^ n := by
      have h4 : (rad x : ℝ) ≤ 2 * 2 ^ n := by
        have := (Radial.mem_shell.mp hn).2
        rw [pow_succ'] at this
        exact_mod_cast this.le
      calc (rad x : ℝ) ^ 3 ≤ (2 * 2 ^ n) ^ 3 := by gcongr
        _ = _ := by rw [mul_pow, ← pow_mul, mul_comm n, pow_mul]; norm_num
    rw [← add_div, div_le_div_iff₀ (by positivity) (by positivity)]
    set E := √(excess (charge i j 1 ν) n)
    have hE : 0 ≤ E := Real.sqrt_nonneg _
    calc (C * B * E + C * B * E) * (rad x : ℝ) ^ 3 ≤ (C * B * E + C * B * E) * (8 * 8 ^ n) := by gcongr
      _ = _ := by ring

/-- The three bounds for the ordinary charge. -/
theorem exists_charge (h : Threshold.BoundaryState β ν) (hij : i ≠ j) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : Site, 64 ≤ rad x →
      |charge i j 1 ν x| ≤ C / rad x ∧
      (∀ k, |charge i j 1 ν (x + step k) - charge i j 1 ν x| ≤ C / (rad x : ℝ) ^ 2) ∧
      ∀ n, x ∈ shell n → |lap (charge i j 1 ν) x| ≤
        C * √(excess (charge i j 1 ν) n) / (rad x : ℝ) ^ 3 := by
  obtain ⟨C, hC, hb⟩ := exists_bound h hij
  have hl : IsLocal i j (window (N := N) i j (unit 0)) (2 ^ 0) :=
    Triangle.source_local (unit_box (by simp))
  have h1 := hb _ 0 hl
  simp only [against_charge h] at h1
  set B := √(sixfold ν (window i j (unit 0)) (2 ^ (0 + 2)))
  have hB : 0 ≤ B := Real.sqrt_nonneg _
  refine ⟨C * (B + 1), by positivity, fun x hx => ?_⟩
  obtain ⟨h2, h3, h4⟩ := h1 x (by omega) hx
  have hle : C * B ≤ C * (B + 1) := mul_le_mul_of_nonneg_left (by linarith) hC.le
  exact ⟨h2.trans (by gcongr), fun k => (h3 k).trans (by gcongr), fun n hn => (h4 n hn).trans (by gcongr)⟩

/-- The Laplace window at a later scale reads at most the size of the observable. -/
theorem exists_reading_bound (h : Threshold.BoundaryState β ν) (hij : i ≠ j) :
    ∃ C : ℝ, 0 < C ∧ ∀ (U : SpinConfiguration N → ℂ) (m n : ℕ), IsLocal i j U (2 ^ m) →
      m + 5 ≤ n → 8 ≤ n → |against i j ν U (wave n)| ≤ C * √(sixfold ν U (2 ^ (m + 2))) := by
  obtain ⟨C, hC, hb⟩ := exists_bound h hij
  obtain ⟨K, hK, hw⟩ := Ratio.Far.wave_mass
  refine ⟨K * (4 * C), by positivity, fun U m n hU hn h8 => ?_⟩
  set B := √(sixfold ν U (2 ^ (m + 2)))
  have hB : 0 ≤ B := Real.sqrt_nonneg _
  rw [against_sum hU.continuous, Finsupp.sum_of_support_subset (wave n) (Ratio.Far.wave_support n)
    (fun x c => c * against i j ν U (unit x)) fun x _ => zero_mul _]
  calc _ ≤ ∑ x ∈ box (2 ^ (n + 2)), |wave n x| * (4 * C * B / 2 ^ n) := by
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
        rw [abs_mul]
        by_cases hx : wave n x = 0
        · simp [hx]
        · have h1 := (Ratio.Far.wave_range (by omega) (x := 0) (Radial.mem_box_iff.mpr (by simp)) hx).1
          rw [sub_zero] at h1
          have h2 : 2 ^ (m + 5) ≤ 2 ^ n := Nat.pow_le_pow_right two_pos hn
          have h3 : 2 ^ 8 ≤ 2 ^ n := Nat.pow_le_pow_right two_pos h8
          have h4 : 2 ^ (m + 5) = 4 * 2 ^ (m + 3) := by ring
          have h5 : (0:ℝ) < rad x := by exact_mod_cast (by omega : 0 < rad x)
          have h6 : (2:ℝ) ^ n ≤ 4 * rad x := by exact_mod_cast h1
          refine mul_le_mul_of_nonneg_left ((hb U m hU x (by omega) (by omega)).1.trans ?_)
            (abs_nonneg _)
          rw [div_le_div_iff₀ h5 (by positivity)]
          calc C * B * 2 ^ n ≤ C * B * (4 * rad x) := by gcongr
            _ = _ := by ring
    _ = (∑ x ∈ box (2 ^ (n + 2)), |wave n x|) * (4 * C * B / 2 ^ n) := by rw [sum_mul]
    _ ≤ K * 2 ^ n * (4 * C * B / 2 ^ n) := mul_le_mul_of_nonneg_right (hw n) (by positivity)
    _ = K * (4 * C) * B := by field_simp

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Near
end
