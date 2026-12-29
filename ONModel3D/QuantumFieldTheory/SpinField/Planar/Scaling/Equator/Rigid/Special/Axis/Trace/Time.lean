module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Trace.Analytic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.Heat
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Plane.Time
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! The actual lattice clock gives both the equal-time norm limit
and the sesquilinear coefficients at two independent real times. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Trace

open Filter Set MeasureTheory Complex Margin
open Critical.Rotation (EnergyPoint Plane)
open Equator.Loop.Time.Light (Index mesh)
open Equator.Loop.Time.Light.Plane (Hilbert time time_add time_star time_zero time_continuous
  time_holomorphic)
open NonGaussian (betaChi)
open scoped Topology InnerProductSpace ComplexConjugate

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {U : Ultrafilter ℕ}
    {V : Ultrafilter Index} {t : ℕ → ℝ}
    {hν : IsFreeBoundaryState betaChi ν}
    {hv : (V : Filter Index) ≤ mesh U} {ht : Tendsto t U atTop}
    {σ : Measure EnergyPoint}

variable {x y : Hilbert hν hv ht} {P : QFTInfra.Foundation.Point 2 → ℝ}

theorem plane_mem (h : NonGaussian.Harmonic.Spectrum.Law P σ) {X : EnergyPoint → ℂ}
    (hc : Continuous X) (hb : ∃ B, ∀ z, ‖X z‖ ≤ B)
    (hh : ∀ s > (0:ℝ), ⟪x,time hν hv ht (s * I) x⟫_ℂ =
      ∫ z, (Reading.heat s z : ℂ) * (conj (X z) * X z) ∂σ) : MemLp X 2 σ := by
  have hs : Tendsto (fun s : ℝ => (s:ℂ) * I) (𝓝[>] 0) (𝓝[{z : ℂ | 0 ≤ z.im}] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa only [ofReal_zero,zero_mul] using
        (continuous_ofReal.mul_const I).continuousWithinAt (x := 0) (s := Ioi 0) |>.tendsto
    filter_upwards [self_mem_nhdsWithin] with s h'
    simpa using (show 0 < s from h').le
  have he := ((time_continuous hν hv ht x 0 (show 0 ≤ (0:ℂ).im from le_rfl)).tendsto.comp hs)
  refine memLp_of_heat_diagonal h hc hb ((tendsto_const_nhds (x := x)).inner he |>.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with s hs' using hh s hs'

theorem time_pair {g : EnergyPoint → ℂ}
    (hn : ∀ᵐ z ∂σ, 0 ≤ z.1) (hg : Integrable g σ)
    (hh : ∀ s > (0:ℝ), ⟪x,time hν hv ht (s * I) y⟫_ℂ =
      ∫ z, (Reading.heat s z : ℂ) * g z ∂σ) (a b : ℝ) :
    ⟪time hν hv ht a x,time hν hv ht b y⟫_ℂ =
      ∫ z, g z * Boost.wave ((b - a) * z.1) ∂σ := by
  have hc : ContinuousOn (fun w => ⟪x,time hν hv ht w y⟫_ℂ) {z : ℂ | 0 ≤ z.im} :=
    continuousOn_const.inner (time_continuous hν hv ht y)
  rw [← ContinuousLinearMap.adjoint_inner_right,← ContinuousLinearMap.star_eq_adjoint,
    ← time_star hν hv ht (show 0 ≤ (a:ℂ).im from le_rfl),conj_ofReal]
  have he := spectrum_time hn hg (time_holomorphic hν hv ht x y) hc hh (b-a)
  rw [ofReal_sub,sub_eq_neg_add,time_add hν hv ht (by simp) (by simp)] at he
  exact he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Trace
