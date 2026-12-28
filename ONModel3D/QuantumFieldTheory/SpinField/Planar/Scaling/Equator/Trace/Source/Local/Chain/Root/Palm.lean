module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local.Chain.Root.Site
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Common.Stokes.Expansion

/-! Count the true lattice cells under the public net law. Conditioning
each cell supplies its own physical volume factor exactly once. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local.Report.External

open Critical NonGaussian MeasureTheory QFTInfra.Foundation
open Stress.Fixed (Observable)
open Stress.Fixed.Construction
open Mesh Posterior
open Mesh.Chain (Jet Label translation)
open Selection.Observation.Estimate.Ward.Detector (marks picked translate_change)
open Response (mesh)

open Mesh.Root (Nets Trim)
open Response.Flux (Flat field)
open Response.Root (Contains localTable anchor_error)
open Selection.Observation.Estimate.Discrete.Common
open Stress (position)

open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin
open Response.Root (Scale)

variable {N : Nets} {b : Bool} {w : Nets.Sample} {R : Finset Site}
    {A : Stokes.Potential} {m n K : ℕ} {x v : Fin m → Point 2} {h M Q : ℝ}

variable {ν : Grid.Law} {d C : ℝ} {X : Observable}

private theorem finite_law {Ω : Type} [MeasurableSpace Ω] (μ : ProbabilityMeasure Ω) :
    SFinite μ.toMeasure := inferInstance

def pairing (N : Nets) (ν : Grid.Law) (W : Grid.Window) (n : ℕ)
    (h M : ℝ) (A : Stokes.Potential) (R : Finset Site) (X : Observable) : ℝ :=
  (mesh n).val ^ 3 * ∑ a ∈ R,
    ∫ σ, Stokes.full ν W (Grid.heights N.k N.D) N.k n h M A a (moveSpin a σ) * X σ ∂ν.toMeasure

theorem record (s : Scale n d h) (hν : IsFreeBoundaryState betaChi ν)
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
    obtain ⟨hi, he⟩ := Stokes.condition s hν W H N.hk hv a hX
    obtain ⟨hj, hf⟩ := (N.cellPalm b a).integral hi
    rw [hℓ] at hf
    exact ⟨hj, hf.trans he.symm⟩
  refine ⟨integrable_finsetSum _ (fun a _ => (hp a).1), ?_⟩
  change (∫ w, ∑ a ∈ R, G a w ∂Nets.law.toMeasure) = _
  rw [integral_finsetSum _ (fun a _ => (hp a).1), pairing, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => (hp a).2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local.Report.External
end
