module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Geometry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Transformation.Vector.Law
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Transformation.Vector.Law
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Flat.GaussianTensor

/-! Equality of finite-dimensional laws from powers of scalar projections. Only local exponential moments are used. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining

namespace Spherical

open Critical MeasureTheory QFTInfra.Foundation Stress
open Critical.Interaction (Kernel)
open Stress.Shear.Net
open Stress.Shear.Positive (vacuum)
open scoped RealInnerProductSpace

variable {Q : FieldLaw 2} {K : Kernel 2} {Δ : ℝ}

open ProbabilityTheory Filter
open Transformation.Vector (projection)
open OrderedPhase.Flat (mixedMoment_component)
open scoped Topology

variable {n : ℕ} {G : Reference.Source}

private theorem exponential_near (h : Reference.Generates G Q)
    (f : Fin n → SpinTest 2) (L : StrongDual ℝ (Fin n → ℝ)) :
    0 ∈ interior (integrableExpSet L (Q.toMeasure.map (fun ω i => ω (f i)))) := by
  have hm : Measurable (fun (ω : Field 2) i => ω (f i)) :=
    Measurable.of_eval fun _ => (continuous_eval_const _).measurable
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [h (∑ i, L (Pi.single i 1) • f i)] with t ht
  have hc : Continuous (fun z => Real.exp (t * L z)) := by fun_prop
  refine (integrable_map_measure hc.aestronglyMeasurable hm.aemeasurable).mpr ?_
  change Integrable (fun ω : Field 2 => Real.exp (t * L (fun i => ω (f i)))) Q.toMeasure
  simp_rw [projection L f]
  exact ht.1

private theorem power_projection (Q : FieldLaw 2)
    (f : Fin n → SpinTest 2) (L : StrongDual ℝ (Fin n → ℝ)) (k : ℕ) :
    (∫ z, L z ^ k ∂(Q.toMeasure.map (fun ω i => ω (f i)))) =
      ∫ ω, (ω (∑ i, L (Pi.single i 1) • f i))^k ∂Q.toMeasure := by
  have hm : Measurable (fun (ω : Field 2) i => ω (f i)) :=
    Measurable.of_eval fun _ => (continuous_eval_const _).measurable
  have hc : Continuous (fun z => L z ^ k) := by fun_prop
  rw [integral_map hm.aemeasurable hc.aestronglyMeasurable]
  simp_rw [projection L f]

theorem law_powers (h : Reference.Generates G Q) (f g : Fin n → SpinTest 2)
    (he : ∀ (a : Fin n → ℝ) (k : ℕ),
      (∫ ω, (ω (∑ i, a i • f i)) ^ k ∂Q.toMeasure) =
        ∫ ω, (ω (∑ i, a i • g i)) ^ k ∂Q.toMeasure) :
    SameLaw Q f g := by
  apply Measure.ext_of_charFunDual
  funext L
  rw [charFunDual_eq_charFun_map_one,charFunDual_eq_charFun_map_one,
    ← complexMGF_mul_I L.continuous.measurable.aemeasurable,
    ← complexMGF_mul_I L.continuous.measurable.aemeasurable]
  refine complex_eq (exponential_near h f L) (exponential_near h g L) ?_ _
  intro k
  rw [power_projection,power_projection,he]

theorem component_powers (hm : Collision.HasProducts Q) (f g : SpinTest 2) (k : ℕ)
    (he : ∀ l : Fin k → Fin 2,
      FirstZero.Ball.RealWord Q l (fun i => projectTest (N := 2) (l i) f) =
        FirstZero.Ball.RealWord Q l (fun i => projectTest (N := 2) (l i) g)) :
    (∫ ω, (ω f)^k ∂Q.toMeasure) = ∫ ω, (ω g)^k ∂Q.toMeasure := by
  have expand := mixedMoment_component (μ := Q) (n := k)
    (fun l u => hm k (fun i => componentTest (l i) (u i)))
  have hx : mixedMoment Q (fun _ : Fin k => f) = mixedMoment Q (fun _ : Fin k => g) := by
    rw [expand,expand]
    exact Finset.sum_congr rfl fun l _ => he l
  simpa only [mixedMoment,Fin.prod_const] using hx

end Spherical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining
end
