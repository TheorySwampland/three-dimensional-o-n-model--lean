module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Port.Chart
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Channel.Turn
import Mathlib.Tactic.Positivity

/-! For one sign of the cut the turned time double reads the actual diagonal entry, including its norm. Transport this identity through any magnetic chart. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Port

open Critical Critical.Interaction Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point)
open Planar.Recovery.Plane (space future)
open Planar.Recovery.Plane.Footprint (planeLift)
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (coordinateFieldMirror coordinateFieldMirror_reflect_apply)
open Scalar (Test)
open Cayley (transform radial Far)
open Selection.Letter.Packet.Field.Plane (zeroMirror zeroMirror_component)
open Collision.Mirror (point point_apply reflect reflect_apply)
open scoped Topology Matrix InnerProductSpace

variable {Q : FieldLaw 2} {c Δ R : ℝ} {d : Scalar.Law Q c Δ}
    {a b : Test Q c} {w : ℂ} {x : Point 2}

open NonGaussian (betaChi)
open Scalar (generators generated Placement Acts)
open UniqueCFT.Modular
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Geometry.Wedge (Motion conjugate mem_conjugate conjugate_mul)
open UniqueCFT.Entropy.Pulse (planeNet)
open Metric
open Pose (near)
open Fast (vector)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {j : space Q →ₗᵢ[ℂ] H} {U V : Motion H}
    {k : Keeps Q Level.Even.Sign.antipode} {B A : VonNeumannAlgebra H}
    {ν : Collision.State} {S : LatticeFamily} {p : RealTest} {Ω x y : H} {F : H → ℝ}
local notation "L" => generated (generators j c)
local notation "P" => planeNet G.net

theorem half (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) (hn : Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    (hΔ : Δ ∈ Ioo (0:ℝ) 1) (g : Placement G j U d k) (h : Arc.Supply G j d)
    (ha : Far a) :
    Quarter.Pairs G.base.1 G.base.2 (j (transform d a).wave) (j (Channel.turn d true ha).wave) 1 := by
  obtain ⟨_,_,hl⟩ := id hQ
  have hr := Planar.Recovery.Plane.mirror_preserving hν hS hl
  let b := transform d a
  obtain ⟨A,hA,hb⟩ := Cross.bound b Δ
  obtain ⟨_,_,hact⟩ := h.action
  have ho := Cross.behind b (Cayley.turnable (Cayley.low d ha))
  have h₁ := Quarter.window hν hS hp hQ hn hΔ d.regular hact hb hA ho.outside (Fast.reads d b hb)
  have hx : MemLp (fun w => exp (Level.reading d.unit b.f w)) 2 Q.toMeasure :=
    b.finite.ae_eq ((reading_ae d.unit _).symm.fun_comp exp)
  have he : Quarter.turn d.tilts hr (Level.reading d.unit b.f) = Level.reading d.unit
      (Channel.turn d true ha).f :=
    Channel.diagonal d ha hr
  have hy : MemLp (fun w => exp (Quarter.turn d.tilts hr (Level.reading d.unit b.f) w))
      2 Q.toMeasure := by
    rw [he]
    exact (Channel.turn d true ha).finite.ae_eq ((reading_ae d.unit _).symm.fun_comp exp)
  have hi := h₁.reads (hr := hr) (mul_pos hA (prepareScale_pos Δ)) g.unit g.angular hx hy
  rw [expVector_congr hx b.finite (reading_ae d.unit _),
    expVector_congr hy (Channel.turn d true ha).finite (by rw [he]; exact reading_ae d.unit _)] at hi
  exact hi

open UniqueCFT.Entropy.PulseWord.Algebra (expect_apply)

theorem pair (r : Cyclic A Ω) (t : Cyclic A.commutant Ω)
    {u : Cyclic B Ω} {v : Cyclic B.commutant Ω}
    (he : conjugate V B = A) (hv : V Ω = Ω) (h : Quarter.Pairs u v x y 1) :
    Quarter.Pairs r t (V x) (V y) 1 := by
  intro Y hY
  let X := V.conjStarAlgEquiv.symm Y
  have hx : X ∈ B := mem_conjugate.mp (show Y ∈ conjugate V B from he.symm ▸ hY)
  have hh : V.conjStarAlgEquiv X = Y := V.conjStarAlgEquiv.apply_symm_apply _
  rw [← hh,expect_apply,LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,V.symm_apply_apply,
    ← Scalar.test_move u v r t he hv hx,V.inner_map_map,V.inner_map_map]
  exact h X hx

theorem first (d : Scalar.Law Q c Δ) (ha : Far a) :
    Channel.turn d false ha = Pose.turn d ha := by
  refine Test.ext (SchwartzMap.ext fun x => ?_)
  rw [Channel.turn_apply]
  change _ = (transform d a).f (tiltMatrix (- -(π/2)) *ᵥ x)
  rw [neg_neg]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Port
end
