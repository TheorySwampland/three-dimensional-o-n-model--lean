module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Annulus.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Annulus.Plan
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Probe.Rigid

/-! The exact finite Gaussian Ward identity, after integration over the refreshed height field. The two fourth-root losses share one sum of endpoint variations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Annulus

open Critical Scaling Filter MeasureTheory QFTInfra.Foundation
open OrderedPhase.Wick (axisDerivative exists_test_lipschitz_bound)
open StatisticalMechanics.Stiffness.Joint (compact_axisDerivative)
open scoped Topology ContDiff
open NonGaussian Mesh
open Mesh.Root (Nets)
open Height.Distance (Profile)
open scoped Classical



namespace Frame

variable (s : Frame)

abbrev m := Probe.meanProduct s.ν s.z (mesh s.n) s.h s.c s.x s.y
abbrev dimension := Price.count s.N.k s.d * s.h⁻¹ ^ 3
abbrev cutoff := Real.exp (-(s.M^2/4))
abbrev rigidPrice (a B : ℝ) := Probe.motionWeight a B * s.dimension ^ 2 * s.cutoff
abbrev error (η : Height.Label) :=
  deviation s.N s.b s.R s.ν s.z s.W s.A s.h s.n s.c s.x s.y (s.refresh η)

variable {s} {a B C E : ℝ}

/-- The fixed compact envelope controls every refreshed table. -/
structure PriceData (s : Frame) (a B C : ℝ) : Prop extends Valid s where
  left_norm : ‖s.x‖ ≤ s.d
  right_norm : ‖s.y‖ ≤ s.d
  rate : 0 < a
  envelope : 1 ≤ B
  price : 0 < C
  motion : Chain.LocalBound (Probe.motion s.u) (Flux.boundary s.u.stream) 0 (Price.span s.d) C 0
  bounded : ∀ η, Probe.Bounds s.ν s.h a B (s.view η)

theorem PriceData.center (hs : s.PriceData a B C) :
    |s.m| ≤ Posterior.momentCost a B 2 :=
  Price.mean_product (hs.bounded (Nets.side s.w s.b).1.2) hs.rate hs.envelope

theorem PriceData.uniform (hs : s.PriceData a B C) (η : Height.Label) :
    Price.Uniform (s.view η) s.u s.h a B s.m s.dimension (Price.span s.d) C :=
  ⟨hs.ready.spacing, hs.toValid.small, hs.rate, hs.envelope, hs.center,
    Price.dimension s.N.hk hs.ready.spacing hs.toValid.small hs.positive, Price.span_one hs.positive,
    Price.marked_pos (hs.toValid.fresh η) hs.ready.positive hs.ready.spacing
      hs.toValid.small hs.positive hs.length hs.left_norm hs.right_norm s.W s.ν s.z s.c,
    hs.price, hs.motion⟩

theorem PriceData.pointwise (hs : s.PriceData a B C) (η : Height.Label)
    (hp : Price.Endpoints s.N s.b (s.refresh η) s.R s.ν s.z s.W s.A s.h s.n
      s.x s.y s.L s.c E)
    (hf : Price.Fitted (s.view η) s.ν (mesh s.n) s.u s.h (s.h*s.M) s.m E
      (s.rigidPrice a B)) :
    s.error η ≤ Price.total s.N.k s.u a B s.d C s.h E s.cutoff := by
  have hphase := hs.toValid.fresh η
  have hcov := Root.covers s.R hphase hs.length hs.ready.positive hs.ready.spacing
    hs.ready.depth hs.ready.width hs.positive hs.carrier
  have hin : Support.Inside (s.view η) (mesh s.n) s.h :=
    (Support.ordinary s.ν s.W hs.ready.positive hs.ready.spacing
      hs.length (s.refresh η) s.L).extend s.z hs.ready.spacing hs.ready.toScale.mesh_le
      s.c s.x s.y
  have hg : 0 ≤ s.rigidPrice a B :=
    mul_nonneg (mul_nonneg (Probe.motionWeight_pos hs.rate hs.envelope).le (sq_nonneg _))
      (Real.exp_pos _).le
  have hr := (hs.uniform η).rigid_of_fitted (hs.bounded η) hin
    (mul_pos hs.ready.spacing (zero_lt_one.trans_le hs.ready.depth)) hs.toValid.room
    (fun _ => Support.shell_room hs.ready.spacing hs.large) hp.1 hf hg
  obtain ⟨j,hj⟩ := hp.bound hs.ready hs.length hs.left hs.right hs.large hphase
    hs.positive hs.left_norm hs.right_norm hs.rate hs.envelope hs.price hs.motion (hs.bounded η)
  exact (hs.ready.design hs.free s.z s.W hs.length hcov s.c hs.left hs.right
    hs.rate hs.envelope (hs.bounded η) j hr).trans (add_le_add hj le_rfl)

theorem PriceData.average (hs : s.PriceData a B C)
    (hr : s.Rigid s.m (s.rigidPrice a B))
    (hi : Integrable s.error Height.law.toMeasure) :
    (∫ η, s.error η ∂Height.law.toMeasure) ≤
      Price.total s.N.k s.u a B s.d C s.h (6 * s.dimension * s.E) s.cutoff := by
  obtain ⟨f,hf,hp⟩ := hs.toValid.panel hr
  obtain ⟨hu,hv⟩ := Price.total_integral s.N.k s.u hs.rate hs.envelope hs.positive
    hs.price hs.ready.spacing s.cutoff hf.integrable hf.nonneg
  refine (integral_mono hi hu fun η => hs.pointwise η (hp η).1 (hp η).2).trans (hv.trans ?_)
  exact Price.total_mono s.N.k s.u hs.rate hs.envelope hs.positive hs.price
    hs.ready.spacing hf.mean

theorem PriceData.cost (hs : s.PriceData a B C)
    (hr : s.Rigid s.m (s.rigidPrice a B))
    (hi : Integrable s.error Height.law.toMeasure)
    {P β : ℝ} (hP : 0 < P) (he : s.E = charge P β s.M) :
    (∫ η, s.error η ∂Height.law.toMeasure) ≤
      Price.totalCost s.N.k s.u a B s.d C P * s.h⁻¹ ^ 35 *
        (Real.sqrt (Real.sqrt (Real.exp (-(β*s.M)))) + s.cutoff) := by
  have hb := hs.average hr hi
  rw [he] at hb
  exact hb.trans (Price.total_le (β := β) s.N.k s.u hs.rate hs.envelope hs.positive
    hs.price hP hs.ready.spacing hs.toValid.small hs.ready.depth hs.ready.width
    (Real.exp_pos _).le)

end Frame


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Annulus
end
