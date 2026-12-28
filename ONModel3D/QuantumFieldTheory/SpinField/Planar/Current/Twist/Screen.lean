module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Prefix
public import ONModel3D.StatisticalMechanics.Susceptibility.Pressure.Definition
public import ONModel3D.StatisticalMechanics.Susceptibility.Ray.Tilt
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Radial.Radius
import ONModel3D.StatisticalMechanics.FixedCenter.Large.Radial.Upper
import ONModel3D.StatisticalMechanics.Susceptibility.Shape.Convex

/-! A field test at one radius controls the actual imaginary pressure
at a fixed multiple of its inverse. The exponential row estimate can
be applied inside the tested box, without changing the physical field. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist

open MeasureTheory NonGaussian Threshold StatisticalMechanics
open Stiffness.Slab (fieldKernel)
open PhaseDiagram.Decay.Radial (rad abs_le_rad)
open Current.Field (dose magnet)

/-- The bulk gain at zero magnetic field, with the chemical potential
on bonds in the time direction. -/
abbrev pressure : ℝ → ℝ :=
  Susceptibility.Pressure.gain betaChi Susceptibility.Ray.axes 0

def weighted (h μ : ℝ) (x : Site) : ℝ :=
  fieldKernel (N := 2) betaChi 0 1 h x * Real.exp (μ * rad x)

def timeCost (h μ : ℝ) (x : Site) : ℝ :=
  fieldKernel (N := 2) betaChi 0 1 h x * (Real.cosh (μ * x 0) - 1)

/-- The thermodynamic inequality only needs to be tested at positive
chemical potentials where the series is summable. -/
def PressureComparison : Prop :=
  ∀ h μ : ℝ, 0 < h → 0 < μ → Summable (timeCost h μ) →
    pressure μ ≤ h ^ 2 / 2 * ∑' x, timeCost h μ x

/-- The three assumptions on the smaller box are dimensionless. The
constant in the exponent can depend on the last ratio bound. -/
def RowEstimate (ν : ProbabilityMeasure (SpinConfiguration 2)) : Prop :=
  ∃ A ε : ℝ, 0 < A ∧ 0 < ε ∧ ∀ D : ℝ, 0 < D →
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (t : ℕ) (h : ℝ), 1 ≤ t → 0 < h →
      A * magnet h ^ 2 / boxDensity ν t ≤ ε →
      (t : ℝ) ^ 3 * h * magnet h ≤ 1 →
      A * magnet h / (h * boxSum ν t) ≤ D →
      Summable (weighted h (c / t)) ∧ h * (∑' x, weighted h (c / t) x) ≤ C * magnet h

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {h μ a : ℝ}

theorem pressure_nonneg (μ : ℝ) : 0 ≤ pressure μ :=
  (Susceptibility.Shape.gain_shape betaChi_pos.le le_rfl Susceptibility.Ray.axes 0).nonneg μ

theorem timeCost_bounds (hh : 0 < h) (hμ : 0 ≤ μ) (ha : μ ≤ a) (x : Site) :
    0 ≤ timeCost h μ x ∧ timeCost h μ x ≤ weighted h a x := by
  have hk := Susceptibility.Kernel.nonneg (N := 2) (i := 0) (j := 1) (by decide) (by decide)
    betaChi_pos hh x
  refine ⟨mul_nonneg hk (sub_nonneg.mpr (Real.one_le_cosh _)), mul_le_mul_of_nonneg_left ?_ hk⟩
  refine (sub_le_self _ zero_le_one).trans ((FixedCenter.Large.Radial.cosh_le_exp _).trans ?_)
  rw [Real.exp_le_exp, abs_mul, abs_of_nonneg hμ]
  exact mul_le_mul ha (abs_le_rad x 0) (abs_nonneg _) (hμ.trans ha)

theorem pressure_le_weighted (hp : PressureComparison) (hh : 0 < h) (hμ : 0 < μ)
    (ha : μ ≤ a) (hs : Summable (weighted h a)) :
    pressure μ ≤ h ^ 2 / 2 * ∑' x, weighted h a x := by
  have ht := timeCost_bounds hh hμ.le ha
  have hc := Summable.of_nonneg_of_le (fun x => (ht x).1) (fun x => (ht x).2) hs
  exact (hp h μ hh hμ hc).trans
    (mul_le_mul_of_nonneg_left (hc.tsum_le_tsum (fun x => (ht x).2) hs) (by positivity))

/-- At the tested radius, the product of volume, field and magnetization
is bounded by the very same test constant. -/
theorem dose_cost (hν : IsFreeBoundaryState betaChi ν) {B : ℝ} {s : ℕ} (hs : 1 ≤ s)
    (hm : magnet (dose ν s) ≤ B * Real.sqrt (boxDensity ν s)) :
    (s : ℝ) ^ 3 * dose ν s * magnet (dose ν s) ≤ B := by
  have hh := Field.dose_pos hν hs
  have hu := boxDensity_pos hν hs
  have hs' : 0 < (s : ℝ) := Nat.cast_pos.mpr hs
  refine (mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ (s : ℝ) ^ 3 * dose ν s)).trans_eq ?_
  rw [dose]
  field_simp

/-- A single choice of pressure scale works at every sufficiently large
tested radius. The tests may be arbitrarily sparse. -/
theorem pressure_of_test (hν : IsFreeBoundaryState betaChi ν) (hr : RowEstimate ν)
    (hp : PressureComparison) {B : ℝ} (hB : 0 < B) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ s : ℕ, k ≤ s →
      magnet (dose ν s) ≤ B * Real.sqrt (boxDensity ν s) →
      (s : ℝ) ^ 3 * pressure (c / s) ≤ C := by
  obtain ⟨A, ε, hA, hε, hrow⟩ := hr
  obtain ⟨k, hk, D, hD, hshrink⟩ := Field.shrink hν hA.le hB hε
  obtain ⟨c, C, hc, hC, hC'⟩ := hrow D hD
  refine ⟨k, hk, c, C / 2 * B, hc, by positivity, fun s hs hm => ?_⟩
  have hs' := hk.trans hs
  have hs₀ : (0 : ℝ) < s := Nat.cast_pos.mpr hs'
  have hh := Field.dose_pos hν hs'
  obtain ⟨t, ht, hts, _, h₁, h₂, h₃⟩ := hshrink s hs hm
  obtain ⟨hsum, hbound⟩ := hC' t _ ht hh h₁ h₂ h₃
  have ht₀ : (0 : ℝ) < t := Nat.cast_pos.mpr ht
  have hg := pressure_le_weighted hp hh (div_pos hc hs₀)
    (div_le_div_of_nonneg_left hc.le ht₀ (Nat.cast_le.mpr hts)) hsum
  calc
    _ ≤ (s : ℝ) ^ 3 * (dose ν s ^ 2 / 2 * ∑' x, weighted (dose ν s) (c / t) x) :=
      mul_le_mul_of_nonneg_left hg (by positivity)
    _ = ((s : ℝ) ^ 3 * dose ν s / 2) *
        (dose ν s * ∑' x, weighted (dose ν s) (c / t) x) := by ring
    _ ≤ ((s : ℝ) ^ 3 * dose ν s / 2) * (C * magnet (dose ν s)) :=
      mul_le_mul_of_nonneg_left hbound (by positivity)
    _ = C / 2 * ((s : ℝ) ^ 3 * dose ν s * magnet (dose ν s)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (dose_cost hν hs' hm) (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist
end
