module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Series
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Box
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Surface

/-! The compact perturbation for the two magnetic insertions of
`xy-cft/dose/table.md`. The temperature changes by the full dose on
each direction. Using all bonds incident to the box gives an exact
homogeneous specification in its interior, including the boundary bonds. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose

open MeasureTheory Filter PowerSeries
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open OrderedPhase.Longitudinal (reweight)
open Exclusion (majorant)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
  {T : ℕ → ℝ} {M R : ℕ} {t C c : ℝ} {A : PowerSeries ℝ}

/-- Centering uses the same critical state on every bond. -/
def score (ν : ProbabilityMeasure (SpinConfiguration 2)) (T : ℕ → ℝ) (M R : ℕ)
    (σ : SpinConfiguration 2) : ℝ :=
  let E := Pressure.energy 2 (incidentBonds (box (M*R)))
  (readings ν E - E σ) / T R

theorem continuous_score (ν : ProbabilityMeasure (SpinConfiguration 2))
    (T : ℕ → ℝ) (M R : ℕ) : Continuous (score ν T M R) :=
  (continuous_const.sub (Pressure.energy 2 (incidentBonds (box (M*R)))).continuous).div_const _

/-- Exact finite-support change of the infinite-volume probability law. -/
def table (ν : ProbabilityMeasure (SpinConfiguration 2)) (T : ℕ → ℝ)
    (M R : ℕ) (t : ℝ) : ProbabilityMeasure (SpinConfiguration 2) :=
  reweight ν (W := fun σ => Real.exp (t * score ν T M R σ))
    (continuous_const.mul (continuous_score ν T M R)).rexp (fun _ => Real.exp_pos _)

theorem table_eq (ν : ProbabilityMeasure (SpinConfiguration 2)) (T : ℕ → ℝ)
    (M R : ℕ) (t : ℝ) (F : SpinConfiguration 2 → ℝ) :
    let B := bondTilt 2 (incidentBonds (box (M*R))) (fun _ => t / T R)
    (∫ σ, F σ ∂(table ν T M R t).toMeasure) =
      (∫ σ, F σ * B σ ∂ν.toMeasure) / (∫ σ, B σ ∂ν.toMeasure) := by
  let S := incidentBonds (box (M*R))
  let z := Real.exp (t * (readings ν (Pressure.energy 2 S) / T R))
  have hz : 0 < z := Real.exp_pos _
  have he (σ : SpinConfiguration 2) :
      Real.exp (t * score ν T M R σ) = z * bondTilt 2 S (fun _ => t / T R) σ := by
    simp only [score, z, S, Pressure.energy_apply, bondTilt_apply, ← Real.exp_add, ← Finset.mul_sum]
    congr 1
    ring
  rw [table, OrderedPhase.Longitudinal.integral_reweight]
  simp_rw [he, mul_left_comm (F _) z, integral_const_mul, mul_div_mul_left _ _ hz.ne']
  rfl

/-- The two forest estimates concern only critical moments. The series A
can be the exponential of the negative vacuum cumulants through order K.
Neither the thermal tilt nor a nonzero heated law is part of this input. -/
def Bounds (ν : ProbabilityMeasure (SpinConfiguration 2)) (T : ℕ → ℝ)
    (M R : ℕ) (C c : ℝ) (A : PowerSeries ℝ) : Prop :=
  constantCoeff A = 1 ∧
    (∀ n, ‖coeff n (A * source ν (score ν T M R) 1)‖ ≤ majorant C c n) ∧
    (∀ n, ‖coeff n (A * source ν (score ν T M R) (window ν R))‖ ≤ majorant C c n)

/-- The support multiplier M is fixed before the constants are chosen. -/
def Forest (ν : ProbabilityMeasure (SpinConfiguration 2)) (T : ℕ → ℝ) (M : ℕ) : Prop :=
  ∃ C > (0 : ℝ), ∃ c > (0 : ℝ), ∀ᶠ R in atTop, ∃ A, Bounds ν T M R C c A

private theorem ratio_error {a b x y : ℝ} (h : |b-1| ≤ y) (hy : y ≤ 1/2)
    (h' : |a-x| ≤ y) (hx : |x| ≤ C) : |a/b-x| ≤ 2 * (1+C) * y := by
  have hb : 1/2 ≤ b := by linarith only [(abs_le.mp h).1,hy]
  have hb' : 0 < b := by linarith only [hb]
  have h0 := (abs_nonneg x).trans hx
  have h1 := (abs_nonneg _).trans h
  rw [div_sub' hb'.ne', abs_div, abs_of_pos hb', div_le_iff₀ hb']
  calc
    _ = |(a-x) - x*(b-1)| := by ring_nf
    _ ≤ |a-x| + |x| * |b-1| := by rw [← abs_mul]; exact abs_sub _ _
    _ ≤ y + C*y := add_le_add h' (mul_le_mul hx h (abs_nonneg _) h0)
    _ = 2 * (1 + C) * y * (1/2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hb (by positivity)

/-- Linear response bound for small doses, uniform at every radius where
the two critical coefficient bounds hold. -/
theorem Bounds.stable (h : Bounds ν T M R C c A) (hC : 0 < C) (hc : 0 < c)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (ht' : t * tail C c ≤ 1/2) :
    |(∫ σ, window ν R σ ∂(table ν T M R t).toMeasure) -
      (∫ σ, window ν R σ ∂ν.toMeasure)| ≤ 2 * (1+C) * (t * tail C c) := by
  obtain ⟨hA,hd,hn⟩ := h
  obtain ⟨sd,bd⟩ := series_bound hC hc hd ht
  obtain ⟨sn,bn⟩ := series_bound hC hc hn ht
  have hx := hn 0
  rw [coeff_zero_eq_constantCoeff_apply, Real.norm_eq_abs] at hx
  simp only [map_mul, hA, source_zero, one_mul, Pi.one_apply, integral_const, probReal_univ,
    one_smul] at bd bn hx
  have hz : 0 < value (A * source ν (score ν T M R) 1) t := by
    linarith only [(abs_le.mp bd).1,ht']
  rw [table, quotient (continuous_score ν T M R) (continuous_window ν R) sn sd hz.ne']
  exact ratio_error bd ht' bn (by simpa [majorant] using hx)

/-- For each accuracy choose a single small dose before taking the
lattice limit. It applies to every moving dose in the closed interval. -/
theorem Forest.uniform (h : Forest ν T M) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > (0 : ℝ), δ ≤ 1 ∧ ∀ᶠ R in atTop, ∀ t ∈ Set.Icc (0 : ℝ) δ,
      |(∫ σ, window ν R σ ∂(table ν T M R t).toMeasure) -
        (∫ σ, window ν R σ ∂ν.toMeasure)| ≤ ε := by
  obtain ⟨C,hC,c,hc,h⟩ := h
  let B := tail C c
  have hB : 0 ≤ B := tail_nonneg hC c
  let e := min (1/2) (ε / (2 * (1+C)))
  have he : 0 < e := lt_min (by norm_num) (by positivity)
  let δ := min 1 (e / (B + 1))
  refine ⟨δ, lt_min zero_lt_one (by positivity), min_le_left .., ?_⟩
  filter_upwards [h] with R hR t ht
  obtain ⟨A,hA⟩ := hR
  have ht' : t * B ≤ e :=
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) ht.1).trans
      ((le_div_iff₀ (by positivity : 0 < B + 1)).mp (ht.2.trans (min_le_right ..)))
  refine (hA.stable hC hc ⟨ht.1,ht.2.trans (min_le_left ..)⟩
    (ht'.trans (min_le_left ..))).trans ?_
  exact (le_div_iff₀' (by positivity : 0 < 2 * (1+C))).mp (ht'.trans (min_le_right ..))

theorem Forest.zero (h : Forest ν T M) {R : ℕ → ℕ} (hR : Tendsto R atTop atTop)
    {s : ℕ → ℝ} (hs : Tendsto s atTop (𝓝[≥] 0)) :
    Tendsto (fun i => (∫ σ, window ν (R i) σ ∂(table ν T M (R i) (s i)).toMeasure) -
      (∫ σ, window ν (R i) σ ∂ν.toMeasure)) atTop (𝓝 0) := by
  obtain ⟨ht,hpos⟩ := tendsto_nhdsWithin_iff.mp hs
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨δ,hδ,_,hδ'⟩ := h.uniform (half_pos hε)
  filter_upwards [hR.eventually hδ',ht.eventually_le_const hδ,hpos] with i hi hi' hn
  rw [Real.dist_eq,sub_zero]
  exact (hi (s i) ⟨hn,hi'⟩).trans_lt (half_lt_self hε)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose
end
