module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local.Chain.Root.Palm
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Work.Site.Condition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Work.Site.Value
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local.Chain.Root.Palm

/-! Sum physical records and integrate them under the thermal Palm law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Work.External

open Critical NonGaussian MeasureTheory QFTInfra.Foundation
open Stress.Fixed (Observable)
open Stress.Fixed.Construction
open Stress.Fixed.Construction.Mesh Posterior
open Stress.Fixed.Construction.Mesh.Chain (Jet Label translation)
open Selection.Observation.Estimate.Ward.Detector (marks picked translate_change)
open Response (mesh)
open Stress.Fixed.Construction.Mesh.Root (Nets Trim)
open Response.Flux (Flat field)
open Response.Root (Contains localTable anchor_error)
open Selection.Observation.Estimate.Discrete.Common
open Stress (position)
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin
open Response.Root (Scale)
open Equator.Trace.Source.Local.Report.External (Frame recorded pairing finite_law)
open Equator.Trace.Source.Local.Report.External.Frame (plan)

variable {β : ℝ}
variable {N : Nets} {b : Bool} {w : Nets.Sample} {R : Finset Site}
    {A : Stokes.Potential} {m n K : ℕ} {x v : Fin m → Point 2} {h M Q : ℝ}

variable {ν : Grid.Law} (s : Frame N b w A x v n h M Q R)

theorem value (hν : Detect.Row β ν) (z : Spacing → Spacing)
    (W : Grid.Window) (X : Observable) :
    (∑ i, (s.plan ν z W i).value ν X) = recorded N b ν W n h M A R X w := by
  have he (i : Fin m) : (s.plan ν z W (.inr i)).value ν X = 0 := rfl
  rw [Fintype.sum_sum_type, Finset.sum_eq_zero (fun i _ => he i), add_zero, recorded]
  rw [s.cover.reindex (fun a i =>
    Stokes.localPair ν W (Grid.heights N.k N.D) N.k n h M A a X (N.cellRecord b a (w,i)))]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [plan]
  split
  · exact Work.Stokes.site_integral hν W (Grid.heights N.k N.D) N.k n s.fraction M
      (N.anchor w (b,j.val)) (N.cellRecord b _ (w,j.val)) A X
  · rfl

variable {d C : ℝ} {X : Observable}

theorem record (s : Scale n d h) (hν : Detect.Row β ν)
    (hℓ : N.length b = n * h) (W : Grid.Window)
    (hv : Response.Flux.Regular (field (Stokes.velocity A)) C) (R : Finset Site)
    (hX : Continuous X) :
    let f := recorded N b ν W n h (Mesh.depth d h) A R X
    Integrable f Nets.law.toMeasure ∧
      (∫ w, f w ∂Nets.law.toMeasure) = pairing N ν W n h (Mesh.depth d h) A R X := by
  let M := Mesh.depth d h
  let H := Grid.heights N.k N.D
  let G (a : Site) (w : Nets.Sample) := ∑ i ∈ N.single w a b,
    Stokes.localPair ν W H N.k n h M A a X (N.cellRecord b a (w,i))
  have hs : SFinite Nets.law.toMeasure := finite_law _
  have hp (a : Site) : Integrable (G a) Nets.law.toMeasure ∧
      (∫ w, G a w ∂Nets.law.toMeasure) = (mesh n).val ^ 3 *
        ∫ σ, Stokes.full ν W H N.k n h M A a (moveSpin a σ) * X σ ∂ν.toMeasure := by
    obtain ⟨hi, he⟩ := Work.Stokes.condition s hν W H N.hk hv a hX
    obtain ⟨hj, hf⟩ := (N.cellPalm b a).integral hi
    rw [hℓ] at hf
    exact ⟨hj, hf.trans he.symm⟩
  refine ⟨integrable_finsetSum _ (fun a _ => (hp a).1), ?_⟩
  change (∫ w, ∑ a ∈ R, G a w ∂Nets.law.toMeasure) = _
  rw [integral_finsetSum _ (fun a _ => (hp a).1), pairing, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => (hp a).2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Work.External
end
