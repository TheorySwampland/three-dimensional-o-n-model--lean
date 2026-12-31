module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Probe.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Test
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Linear
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local.Chain.Probe.Color
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Common.Exterior
import Mathlib.Tactic.Ring

/-! Integrate the scalar residual against one smooth density.
Only the magnetic factors depend on its center. The common
tensor can be any bounded observable in the exterior test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open Stress.Fixed Stress.Fixed.Construction Mesh Response
open Equator.Trace.Source.Local.Report.External
open Selection.Observation.Estimate.Discrete.Common
open OrderedPhase.Wick (axisDerivative)
open StatisticalMechanics.Stiffness.Joint (compact_axisDerivative tsupport_axisDerivative_subset)
open QFTInfra.LatticeMaximalCorrelation (shift)
open scoped Topology ContDiff

variable {ν : Grid.Law} {z : Spacing → Spacing} {n r : ℕ}
    {f : RealTest} {h D : ℝ} {X : Observable} {i : Fin 3} {d : Fin 2}

private theorem paired {F : Point 2 → Observable}
    (hF : Continuous F.uncurry) (hX : Integrable X ν.toMeasure) :
    Continuous (fun y => ∫ σ, F y σ * X σ ∂ν.toMeasure) := by
  have hc := (Probe.continuous_pair (G := fun _ _ => 1) hF continuous_const hX).comp
    (continuous_id.prodMk (continuous_const (y := (0 : Point 2))))
  simpa only [Function.comp_def,id_eq,mul_one,mul_comm] using hc

def average (F : Point 2 → Observable) (f : RealTest) : Observable :=
  fun σ => ∫ y, F y σ * f y

theorem averaged_prediction {F G : Point 2 → Observable}
    (hF : Continuous F.uncurry) (hG : Continuous G.uncurry)
    (hf : HasCompactSupport ⇑f) (hr : 0 < r) (hx : IsBoundedObservable X)
    (hs : DependsOn (average F f - X * average G f) (box r : Set Site))
    (he : ∀ y ∈ tsupport ⇑f, prediction (F y - X * G y) r ≤ D) :
    prediction (average F f - X * average G f) r ≤ Probe.mass f * D := by
  have hb : IsBoundedObservable (average F f - X * average G f) :=
    (IsBoundedObservable.of_continuous (Probe.weighted_continuous hf hF)).sub
      (hx.mul (IsBoundedObservable.of_continuous (Probe.weighted_continuous hf hG)))
  refine (prediction_le_iff_wall hr hb.1 (hb.integrable _) hs).mpr ?_
  intro Y hy
  have hy' : IsBoundedObservable Y := ⟨hy.measurable,1,hy.unit⟩
  have hy₁ : Integrable Y (freeCube r).toMeasure := hy'.integrable _
  have hy₂ : Integrable (X * Y) (freeCube r).toMeasure := (hx.mul hy').integrable _
  have hw (U V : Observable)
      (hu : IsBoundedObservable U) (hv : IsBoundedObservable V) :
      (∫ σ, (U-X*V) σ * Y σ ∂(freeCube r).toMeasure) =
        (∫ σ, U σ * Y σ ∂(freeCube r).toMeasure) -
        ∫ σ, V σ * (X*Y) σ ∂(freeCube r).toMeasure := by
    simp only [Pi.sub_apply,Pi.mul_apply,sub_mul,mul_assoc,mul_left_comm (X _)]
    exact integral_sub ((hu.mul hy').integrable _) ((hv.mul (hx.mul hy')).integrable _)
  rw [hw (average F f) (average G f) (.of_continuous (Probe.weighted_continuous hf hF))
    (.of_continuous (Probe.weighted_continuous hf hG))]
  simp only [average]
  rw [← Probe.integrate_one hf hF hy₁,← Probe.integrate_one hf hG hy₂]
  refine Probe.integrate_error hf (paired hF hy₁) (paired hG hy₂) ?_
  intro y hy₀
  have hu : IsBoundedObservable (F y) := .of_continuous
    (hF.comp (continuous_const.prodMk continuous_id))
  have hv : IsBoundedObservable (G y) := .of_continuous
    (hG.comp (continuous_const.prodMk continuous_id))
  have hb' : IsBoundedObservable (F y - X * G y) := hu.sub (hx.mul hv)
  rw [← hw _ _ hu hv]
  exact (hy.le_prediction hr hb'.1 (hb'.integrable _)).trans (he y hy₀)

def smoothed (z : Spacing → Spacing) (n : ℕ) (d : Fin 2)
    (f : RealTest) (hf : HasCompactSupport ⇑f) (h : ℝ) : Observable :=
  Smoothing.read z (mesh n) f hf h ∘ color d

theorem average_signal (hh : 0 < h) (hf : HasCompactSupport ⇑f) :
    average (fun y => signal z (mesh n) h y d) f = smoothed z n d f hf h :=
  funext fun σ => Probe.integrate_signal z (mesh n) hh hf (color d σ)

theorem average_moving (hh : 0 < h) (hf : HasCompactSupport ⇑f) :
    average (fun y => moving z (mesh n) h y (0,i) d) f =
      -smoothed z n d (axisDerivative i f) (compact_axisDerivative i hf) h :=
  funext fun σ => Probe.integrate_speed z (mesh n) hh hf (color d σ) i

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport
end
