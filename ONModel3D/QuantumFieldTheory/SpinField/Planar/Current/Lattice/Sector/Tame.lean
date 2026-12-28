module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Value

/-!
# Families bounded at the scale of the sequence

A family is tame if its supports and its free absolute predictions are
bounded in units of the sequence of radii. The limiting functional is
linear on tame families, and it is bounded by the prediction with one
constant for all families.

-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector

open Critical NonGaussian MeasureTheory Filter
open Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Construction.Displacement
open Stress.Fixed.Construction.Displacement.Odd
open Shell (mirror mirror_nonneg)
open StatisticalMechanics.PhaseDiagram (rotateConfig)
open QFTInfra.LatticeMaximalCorrelation (shift axisReflection)
open Displacement.Fold (both pair side window scale top offset M skew)
open Displacement.Posterior (Local)
open Displacement.Report.Projection (turn)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {Y Z : ℕ → Observable} {a b : ℕ}
  {η : ℝ} {r h : ℕ → ℕ} {A : ℕ → ℝ} {R B : ℝ} {t : ℕ → ℕ}

/-- Bounded readings in cubes of radius t j, with bounded predictions there. -/
structure Within (r t : ℕ → ℕ) (R B : ℝ) (Z : ℕ → Observable) : Prop where
  bounded : ∀ᶠ j in atTop, IsBoundedObservable (Z j)
  support : ∀ᶠ j in atTop, DependsOn (Z j) (box (t j) : Set Site)
  lower : ∀ᶠ j in atTop, r j < t j
  upper : ∀ᶠ j in atTop, (t j : ℝ) ≤ R * r j
  small : ∀ᶠ j in atTop, prediction (Z j) (t j) ≤ B

def Tame (r : ℕ → ℕ) (Z : ℕ → Observable) : Prop := ∃ t R B, Within r t R B Z

theorem Within.nonneg (hZ : Within r t R B Z) : 0 ≤ B := by
  obtain ⟨j, hj⟩ := hZ.small.exists
  exact (prediction_nonneg _ _).trans hj

/-- The bound at every index beyond some point. -/
theorem Extremal.ratio_bound (he : Extremal ν a b η r h A) (hν : IsFreeBoundaryState betaChi ν)
    (ht : BoundedTwist) : ∃ C : ℝ, 0 < C ∧ ∀ (t : ℕ → ℕ) (R B : ℝ) (Z : ℕ → Observable),
      Within r t R B Z → ∀ᶠ j in atTop, |ratio ν a b r h Z j| ≤ C * R ^ 2 * B := by
  obtain ⟨C, hC, hc⟩ := he.pairing hν ht
  refine ⟨C, hC, fun t R B Z hZ => ?_⟩
  have hB := hZ.nonneg
  filter_upwards [hc, hZ.bounded, hZ.support, hZ.lower, hZ.upper, hZ.small,
    eventually_gt_atTop ⌈8 * R⌉₊] with j hj h₁ h₂ h₃ h₄ h₅ h₆
  have hr₀ : (0 : ℝ) < r j := by
    have := he.large j
    exact_mod_cast (by omega : 0 < r j)
  have hfar : 8 * t j < h j := by
    have hd := he.distant j
    have h₇ : 8 * R < j := Nat.lt_of_ceil_lt h₆
    have h₈ : (8 : ℝ) * t j < j * r j := by
      calc
        _ ≤ 8 * (R * r j) := mul_le_mul_of_nonneg_left h₄ (by norm_num)
        _ = 8 * R * r j := by ring
        _ < _ := mul_lt_mul_of_pos_right h₇ hr₀
    have h₉ : 8 * t j < j * r j := by exact_mod_cast h₈
    omega
  have hp := hj (t j) h₃ hfar (Z j) h₁ h₂
  have ha := he.amount_pos j
  rw [ratio, abs_div, abs_of_pos (pow_pos ha 2), div_le_iff₀ (pow_pos ha 2)]
  refine hp.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
  have hq : (t j : ℝ) / r j ≤ R := (div_le_iff₀ hr₀).mpr h₄
  have hq₀ := prediction_nonneg (Z j) (t j)
  gcongr

theorem Extremal.tends (he : Extremal ν a b η r h A) (hν : IsFreeBoundaryState betaChi ν)
    (ht : BoundedTwist) (hZ : Tame r Z) :
    Tendsto (ratio ν a b r h Z) (hyperfilter ℕ) (𝓝 (value ν a b r h Z)) := by
  obtain ⟨C, _, hc⟩ := he.ratio_bound hν ht
  obtain ⟨t, R, B, hZ⟩ := hZ
  exact tends_limit (hyper_le (hc t R B Z hZ))

/-- One constant bounds the functional on all families. -/
theorem Extremal.value_bound (he : Extremal ν a b η r h A)
    (hν : IsFreeBoundaryState betaChi ν) (ht : BoundedTwist) :
    ∃ C : ℝ, 0 < C ∧ ∀ (t : ℕ → ℕ) (R B : ℝ) (Z : ℕ → Observable),
      Within r t R B Z → |value ν a b r h Z| ≤ C * R ^ 2 * B := by
  obtain ⟨C, hC, hc⟩ := he.ratio_bound hν ht
  exact ⟨C, hC, fun t R B Z hZ => le_of_tendsto (he.tends hν ht ⟨t, R, B, hZ⟩).abs
    (hyper_le (hc t R B Z hZ))⟩

/-- A family whose predictions vanish has value zero. -/
theorem Extremal.value_null (he : Extremal ν a b η r h A)
    (hν : IsFreeBoundaryState betaChi ν) (ht : BoundedTwist)
    (hZ : ∀ ε : ℝ, 0 < ε → Within r t R ε Z) : value ν a b r h Z = 0 := by
  obtain ⟨C, hC, hc⟩ := he.value_bound hν ht
  refine abs_eq_zero.mp (le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (abs_nonneg _))
  have hp : 0 < C * R ^ 2 + 1 := by positivity
  refine (hc t R _ Z (hZ (ε / (C * R ^ 2 + 1)) (by positivity))).trans ?_
  rw [zero_add, mul_div_assoc', div_le_iff₀ hp]
  nlinarith only [hε]

theorem ratio_add (ν : ProbabilityMeasure (SpinConfiguration 2)) (a b : ℕ) (r h : ℕ → ℕ)
    {j : ℕ} (hY : IsBoundedObservable (Y j)) (hZ : IsBoundedObservable (Z j)) :
    ratio ν a b r h (fun j => Y j + Z j) j = ratio ν a b r h Y j + ratio ν a b r h Z j := by
  have hF := far_bounded ν a b (r j) (h j)
  rw [ratio, ratio, ratio, ← add_div]
  congr 1
  rw [← integral_add ((hY.mul hF).integrable ν) ((hZ.mul hF).integrable ν)]
  exact integral_congr_ae (.of_forall fun σ => add_mul _ _ _)

theorem ratio_smul (ν : ProbabilityMeasure (SpinConfiguration 2)) (a b : ℕ) (r h : ℕ → ℕ)
    (c : ℕ → ℝ) (Z : ℕ → Observable) (j : ℕ) :
    ratio ν a b r h (fun j => c j • Z j) j = c j * ratio ν a b r h Z j := by
  rw [ratio, ratio, ← mul_div_assoc, ← integral_const_mul]
  congr 1
  exact integral_congr_ae (.of_forall fun σ => mul_assoc _ _ _)

theorem Extremal.value_add (he : Extremal ν a b η r h A)
    (hν : IsFreeBoundaryState betaChi ν) (ht : BoundedTwist) (hY : Tame r Y) (hZ : Tame r Z) :
    value ν a b r h (fun j => Y j + Z j) = value ν a b r h Y + value ν a b r h Z := by
  refine (((he.tends hν ht hY).add (he.tends hν ht hZ)).congr' ?_).limUnder_eq
  obtain ⟨t, R, B, hy⟩ := hY
  obtain ⟨s, S, D, hz⟩ := hZ
  filter_upwards [hyper_le hy.bounded, hyper_le hz.bounded] with j h₁ h₂
  exact (ratio_add ν a b r h h₁ h₂).symm

/-- Coefficients may depend on the index and converge. -/
theorem Extremal.value_smul (he : Extremal ν a b η r h A)
    (hν : IsFreeBoundaryState betaChi ν) (ht : BoundedTwist) {c : ℕ → ℝ} {d : ℝ}
    (hc : Tendsto c atTop (𝓝 d)) (hZ : Tame r Z) :
    value ν a b r h (fun j => c j • Z j) = d * value ν a b r h Z := by
  have hc' : Tendsto c (hyperfilter ℕ) (𝓝 d) :=
    fun U hU => hyper_le (hc hU)
  refine ((hc'.mul (he.tends hν ht hZ)).congr fun j => ?_).limUnder_eq
  exact (ratio_smul ν a b r h c Z j).symm

theorem value_congr (hZ : ∀ᶠ j in atTop, Y j = Z j) :
    value ν a b r h Y = value ν a b r h Z := by
  have hr : ratio ν a b r h Y =ᶠ[hyperfilter ℕ] ratio ν a b r h Z := by
    filter_upwards [hyper_le hZ] with j hj
    rw [ratio, ratio, hj]
  unfold value limUnder
  rw [map_congr hr]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector
end
