module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Projection.Raw
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Threshold.Transport.Site
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Line

/-!
# Calibration by two fixed point pairs

The unit and exponent of the magnetic space are determined by the
two axis readings. The same scalar functions of the original lattice
readings converge along every realizing sequence.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Projection

open Critical MeasureTheory Set Module Filter
open NonGaussian (betaChi)
open Thermal
open Thermal.Crossing (Spectrum)
open Selection.Threshold Selection.Threshold.Transport
open scoped Topology InnerProductSpace

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {Δ : ↥(clusterLaws ν S p) → ℝ}
    {σ : ↥(clusterLaws ν S p) → Spectrum}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (d : ∀ x : ↥(clusterLaws ν S p), Bond.Radial x.val (Δ x) (σ x))
    (x : ↥(clusterLaws ν S p))

open Stress.Insertion.Radial (Raw Word lin energy)
open Stress (magneticExtension)
open Critical.Interaction
open NonGaussian.Harmonic.Pair (axisPoint axis_ne)
open Equator.Rigid (line)
open QFTInfra.Foundation

variable {R : SiteWord → ℝ}

def axisSite (r : ℝ) (hr : 0 < r) : SiteWord :=
  ⟨2,![0,0],![axisPoint r,0],Matrix.injective_pair_iff_ne.mpr (axis_ne hr)⟩

def sample (μ : FieldLaw 2) : SiteWord → ℝ := fun w => w.eval μ

def grid (ν : ProbabilityMeasure (SpinConfiguration 2)) (S : LatticeFamily) (p : RealTest)
    (a : Spacing) : SiteWord → ℝ := fun w => w.grid ν S p a

def unit (R : SiteWord → ℝ) : ℝ := Real.sqrt (R (axisSite 1 one_pos))⁻¹

def exponent (R : SiteWord → ℝ) : ℝ :=
  Real.log (R (axisSite 2 zero_lt_two) * unit R ^ 2) / (-2 * Real.log 2)

theorem unit_eq : unit (sample x.val) = (d x).unit.val := by
  change Real.sqrt (line x.val 1)⁻¹ = _
  rw [(d x).line one_pos,Real.one_rpow,one_div,inv_inv,Real.sqrt_sq (d x).unit.property.le]

include d in
theorem power_eq :
    sample x.val (axisSite 2 zero_lt_two) * unit (sample x.val)^2 = (2:ℝ)^(-2 * Δ x) := by
  rw [unit_eq d x]
  change line x.val 2 * _ = _
  exact (eq_div_iff (pow_pos (d x).unit.property _).ne').mp ((d x).line zero_lt_two)

include d in
theorem exponent_eq : exponent (sample x.val) = Δ x := by
  rw [exponent,power_eq d x,Real.log_rpow zero_lt_two]
  have hl : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  field_simp

include d in
theorem unit_continuousAt : ContinuousAt unit (sample x.val) := by
  have h : sample x.val (axisSite 1 one_pos) ≠ 0 := by
    change line x.val 1 ≠ 0
    rw [(d x).line one_pos,Real.one_rpow]
    exact div_ne_zero one_ne_zero (pow_pos (d x).unit.property _).ne'
  exact ((continuous_apply _).continuousAt.inv₀ h).sqrt

include d in
theorem exponent_continuousAt : ContinuousAt exponent (sample x.val) := by
  have h : sample x.val (axisSite 2 zero_lt_two) * unit (sample x.val)^2 ≠ 0 := by
    rw [power_eq d x]
    exact (Real.rpow_pos_of_pos zero_lt_two _).ne'
  exact (((continuous_apply _).continuousAt.mul ((unit_continuousAt d x).pow 2)).log h).div_const _

include hν hS hp in
theorem grid_limit {a : ℕ → Spacing} (ha : Vanishing a)
    (hl : Tendsto (fun j => law ν S (probeUnit ν S p) (a j)) atTop (𝓝 x.val)) :
    Tendsto (fun j => grid ν S p (a j)) atTop (𝓝 (sample x.val)) :=
  tendsto_pi_nhds.mpr fun w => w.sync hν hS hp x a ha hl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Projection
end
