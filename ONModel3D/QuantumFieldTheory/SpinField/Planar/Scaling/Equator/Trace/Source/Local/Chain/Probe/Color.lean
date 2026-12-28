module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local.Chain.Integral
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Detector.Lattice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Chain.Marked.Signal
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Orthogonal

/-! Both spin coordinates of each external radial report.
The finite net can carry any number of these additional probes. -/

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

open StatisticalMechanics.PhaseDiagram (rotateConfig)

def color (l : Fin 2) : SpinConfiguration 2 ≃ₜ SpinConfiguration 2 :=
  rotateConfig (N := 2) (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap l 0))

theorem color_zero (l : Fin 2) (σ : SpinConfiguration 2) (x : Site) :
    (color l σ x).val 0 = (σ x).val l := by
  change (σ x).val (Equiv.swap l (0 : Fin 2) 0) = (σ x).val l
  rw [Equiv.swap_apply_right]

variable {I : Type} {m : ℕ} (T : Grid.Table I) (z : Spacing → Spacing)
    (b : Spacing) (h : ℝ)

def signal (x : Point 2) (d : Fin 2) : Observable :=
  Response.Probe.signal z b h x ∘ color d

def moving (x : Point 2) (v : Label) (d : Fin 2) : Observable :=
  Response.Probe.moving z b h x v ∘ color d

theorem continuous_signal (x : Point 2) (d : Fin 2) : Continuous (signal z b h x d) :=
  (Response.Probe.continuous_slice (Response.Probe.continuous_signal z b h) x).comp
    (color d).continuous

theorem continuous_moving (x : Point 2) (v : Label) (d : Fin 2) :
    Continuous (moving z b h x v d) :=
  (Response.Probe.continuous_moving z b h x v).comp (color d).continuous

def extend (x : Fin m → Point 2) : Grid.Table (I ⊕ Fin m) where
  root := Sum.inl T.root
  pos := Sum.elim T.pos x
  signal j := Sum.elim (fun i => T.signal (i, j.2))
    (fun i => h ^ 4 • signal z b h (x i) j.2) j.1
  velocity i v d := Sum.elim (fun j => T.velocity j v d)
    (fun j => h ^ 4 • moving z b h (x j) v d) i

theorem extend_finite {ν : Grid.Law} (ht : Response.Probe.FiniteMoment ν T)
    (x : Fin m → Point 2) :
    Response.Probe.FiniteMoment ν (extend T z b h x) := by
  constructor
  · rintro ⟨i|i, d⟩
    · exact ht.signal (i, d)
    exact (Posterior.Window.const ν (h ^ 4)).mul
      (Response.Probe.of_continuous (continuous_signal z b h (x i) d))
  rintro (i|i) v d
  · exact ht.velocity i v d
  exact (Posterior.Window.const ν (h ^ 4)).mul
    (Response.Probe.of_continuous (continuous_moving z b h (x i) v d))

def product (x : Fin m → Point 2) (l : Fin m → Fin 2) : Observable :=
  fun σ => ∏ i, signal z b h (x i) (l i) σ

def variation (x : Fin m → Point 2) (l : Fin m → Fin 2) (v : Fin m → Point 2)
    (k : Fin m) : Observable := fun σ =>
  (∑ d, v k d * moving z b h (x k) (0, d) (l k) σ) *
    ∏ i ∈ Finset.univ.erase k, signal z b h (x i) (l i) σ

theorem product_eq (x : Fin m → Point 2) (l : Fin m → Fin 2) (σ : SpinConfiguration 2) :
    magnetic (extend T z b h x) (marks I l) σ = (h ^ 4) ^ m * product z b h x l σ := by
  change (∏ i, h ^ 4 * signal z b h (x i) (l i) σ) = _
  rw [Finset.prod_mul_distrib, Fin.prod_const, product]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local.Report.External
end
