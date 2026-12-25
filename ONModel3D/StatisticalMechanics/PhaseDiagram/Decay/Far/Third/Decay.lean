module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Energy.Flux.Result
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Mirror
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Growth.Envelope
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Leg.Pair

/-! One double label with a near ordinary label and a far one, twoplane/regular.md (3):
the far label costs its two-point function, and the near one the smoothed amplitude at its
distance. The near pair is a local observable of charge one with small reflected squares. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far

open MeasureTheory
open Duration (Window window unit window_unit)
open Growth (table labels triple envelope)
open Ratio (IsLocal echo sixfold signal evenPart turn)
open Radial (rad)
open Energy
open QuantumFieldTheory.SpinField.Critical.Charge (coord)
open QuantumFieldTheory.SpinField.NonGaussian.Charge.Tail (radius)
open QuantumFieldTheory.SpinField
open QFTInfra.LatticeMaximalCorrelation (Normal)
open scoped ComplexConjugate

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)} {β ρ : ℝ}

/-- The signal of a local observable of charge one decays like the inverse distance, with
the root of its reflected squares. -/
theorem signal_decay (h : Threshold.BoundaryState β ν) (hij : i ≠ j) :
    ∃ C : ℝ, 0 < C ∧ ∀ (U : SpinConfiguration N → ℂ) (m : ℕ), IsLocal i j U (2 ^ m) → ∀ x : Site,
      2 * 2 ^ (m + 2) ≤ rad x →
        |signal i j ν U x| ≤ C * √(sixfold ν U (2 ^ (m + 2))) / rad x := by
  obtain ⟨hr, hs, _⟩ := Current.signed h
  obtain ⟨K, hK, he⟩ := NonGaussian.Harmonic.Prediction.estimate (Spin N)
  refine ⟨2 * (2048 * K * (√750 * 2)), by positivity, fun U m hU x hx => ?_⟩
  obtain ⟨h1, h2, h3, _⟩ := scale_card m
  have hB := sixfold_pos hr hU
  set B := sixfold ν U (2 ^ (m + 2))
  have hD : (0:ℝ) < ((2 ^ (m + 2) : ℕ) : ℝ) := by positivity
  have hc (c : Fin 2) := (far_cross (P := B / (2 ^ (m + 2) : ℕ))
    (Q := 750 / (2 * 2 ^ (m + 2) : ℕ)) hK he hr (part_ball (even_local hU) c)
    (part_ball (spin_local (i := i) (j := j) (2 ^ m)) c) h1 h2 (by positivity) (by positivity)
    (even_priced hs hr hij hU h3 (by positivity) c) (spin_priced h hij (by positivity) c)
    (lag_even hr (part_ball (even_local hU) c).memLp
      (part_ball (spin_local (i := i) (j := j) (2 ^ m)) c).memLp
      (part_even (even_even U) c) (part_even spin_even c))).value x hx
  have hroot : √(B / (2 ^ (m + 2) : ℕ) * (750 / (2 * 2 ^ (m + 2) : ℕ))) * (2 * 2 ^ (m + 2) : ℕ) ≤
      √750 * 2 * √B := by
    have e1 : B / (2 ^ (m + 2) : ℕ) * (750 / (2 * 2 ^ (m + 2) : ℕ)) ≤
        (√750 * √B / (2 ^ (m + 2) : ℕ)) ^ 2 := by
      rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt hB, Nat.cast_mul]
      rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
      push_cast
      nlinarith [mul_nonneg hB (by positivity : (0:ℝ) ≤ ((2:ℝ) ^ (m + 2)) ^ 3 )]
    refine (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt e1) (Nat.cast_nonneg _)).trans ?_
    rw [Real.sqrt_sq (by positivity), Nat.cast_mul]
    refine le_of_eq ?_
    field_simp
    push_cast; ring
  have hrx : (0:ℝ) ≤ rad x := Nat.cast_nonneg _
  have h5 : signal i j ν U x = lag ν.toMeasure (part (evenPart U) 0) (part (spin i j) 0) x +
      lag ν.toMeasure (part (evenPart U) 1) (part (spin i j) 1) x := by
    rw [signal_cross hs hij hU]
    simp only [cross, Fin.sum_univ_two, lag]
  have h6 : 2048 * K * √(B / (2 ^ (m + 2) : ℕ) * (750 / (2 * 2 ^ (m + 2) : ℕ))) *
      (2 * 2 ^ (m + 2) : ℕ) ≤ 2048 * K * (√750 * 2 * √B) := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hroot (by positivity)
  rw [h5]
  refine (abs_add_le _ _).trans ((add_le_add (hc 0) (hc 1)).trans ?_)
  rw [← add_div]
  refine div_le_div_of_nonneg_right ?_ hrx
  linarith

/-- The near pair at the origin as a local observable. -/
def pairing (i j : Fin N) (z : Site) (σ : SpinConfiguration N) : ℂ :=
  window i j (unit 0) σ ^ 2 * conj (window i j (unit z) σ)

theorem unit_box {z : Site} {r : ℕ} (hz : radius z ≤ r) : (unit z).support ⊆ box r := by
  refine Finsupp.support_single_subset.trans (Finset.singleton_subset_iff.mpr ?_)
  exact QuantumFieldTheory.SpinField.NonGaussian.Charge.Tail.radius_le.mp hz

theorem pairing_local {z : Site} {r : ℕ} (hz : radius z ≤ r) : IsLocal i j (pairing i j z) r :=
  Ratio.triple_local (unit 0) (unit z) (unit_box (by simp)) (unit_box hz)

theorem triple_le_signal (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (z y : Site) :
    triple i j ν 0 z y ≤ 2 * signal i j ν (pairing i j z) y := by
  have hc (z : Site) : Continuous fun σ : SpinConfiguration N => labels i j {0, 0} {z, y} σ :=
    Growth.Chain.continuous_labels i j _ _
  have ht (z : Site) : triple i j ν 0 z y = ∫ σ, (labels i j {0, 0} {z, y} σ).re ∂ν.toMeasure :=
    Growth.Chain.table_eq i j ν _ _
  have hi (z : Site) : Integrable (fun σ => (labels i j {0, 0} {z, y} σ).re) ν.toMeasure :=
    (Complex.continuous_re.comp (hc z)).integrable_of_hasCompactSupport (.of_compactSpace _)
  have h0 : 0 ≤ triple i j ν 0 (turn z) y := Growth.Chain.table_nonneg hij h _ _
  have he : 2 * signal i j ν (pairing i j z) y =
      triple i j ν 0 z y + triple i j ν 0 (turn z) y := by
    rw [ht, ht, ← integral_add (hi _) (hi _), signal, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun σ => ?_)
    have h1 (z : Site) : labels i j {0, 0} {z, y} σ =
        coord i j (σ 0) ^ 2 * conj (coord i j (σ z)) * conj (coord i j (σ y)) := by
      simp only [labels, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
        Multiset.prod_cons, Multiset.prod_singleton]
      ring
    have h2 : turn (0 : Site) = 0 := by simp [turn]
    simp only [h1, evenPart, pairing, window_unit, Function.comp_apply, h2]
    rw [← Complex.add_re, show (2:ℝ) * _ = ((2:ℝ) * _ : ℝ) from rfl, ← Complex.re_ofReal_mul]
    congr 1
    push_cast; ring
  linarith

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far
end
