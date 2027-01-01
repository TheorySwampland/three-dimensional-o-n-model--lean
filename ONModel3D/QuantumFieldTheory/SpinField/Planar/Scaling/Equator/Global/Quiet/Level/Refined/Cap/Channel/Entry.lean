module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Channel.Turn
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Norm.Mirror
import Mathlib.Tactic.FunProp

/-! Inner products of the two quarter observations are Kelvin pairings of the full Euclidean exponentials, with the original common normalization. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Channel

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
open Planar.Recovery.Plane (reflected_complex mirror_preserving)
open Cayley (pairing joint)
open Selection.Letter.Packet.Field
open Uniqueness.Rank.Radial.Wall.Read (gain)

variable {ν : Collision.State} {S : LatticeFamily} {p : RealTest}

def product (x y : ℝ) : ℂ := ((exp x * exp y : ℝ) : ℂ)

theorem measurable : Measurable (Function.uncurry product) := by
  change Measurable (fun z : ℝ × ℝ => ((exp z.1 * exp z.2 : ℝ) : ℂ))
  fun_prop

theorem entry (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hQ : Q ∈ clusterLaws ν S p) (a b : Test Q c) :
    ⟪a.wave,b.wave⟫_ℂ = Cayley.pairing Q c product a.f b.f := by
  have hn := law_ne_zero_of_second (cluster_unit hν hS hp hQ).2
  obtain ⟨l,ha,hl⟩ := hQ
  let z := mirror_preserving hν hS hl
  have hh (f : Test Q c) := lift_future f.finite
    ((Real.continuous_exp.measurable.comp
      (f.measurable (D := future) f.inside.2)).aestronglyMeasurable)
  rw [Test.wave,Test.wave,expVector,expVector,← reflected_complex hν hS ha hl hn (hh a) (hh b),
    L2.inner_def]
  refine integral_congr_ae ?_
  have he : ⇑(Lp.compMeasurePreservingₗᵢ ℂ zeroMirror z (Level.lift a.finite)) =ᵐ[Q.toMeasure]
      fun w => (exp (Level.value c a.f (zeroMirror w)):ℂ) :=
    (Lp.coeFn_compMeasurePreserving _ z).trans
      (z.quasiMeasurePreserving.ae_eq_comp (lift_ae a.finite))
  filter_upwards [he,lift_ae b.finite] with w hw hw'
  rw [hw,hw']
  simp [product,mul_comm,-Complex.ofReal_exp]

theorem joint_turn (d : Scalar.Law Q c Δ) (e h : Bool) (ha : Far a) (hb : Far b) :
    Cayley.pairing Q c product (turn d e ha).f (turn d h hb).f =
      Cayley.joint Q c product (shape e (radial d a).f) (shape h b.f) := by
  rw [← joint_transform d e h (radial d a) b product measurable]
  let f := shape e (transform d (radial d a)).f
  let g := shape h (transform d b).f
  refine Eq.trans ?_ ((d.tilts (-(π/2))).integral_comp (tiltField (-(π/2))).measurableEmbedding
    (fun w => product (Level.value c f w) (Level.value c g w)))
  exact integral_congr_ae (.of_forall fun w =>
    congrArg₂ product (reflected d e ha w) (plain d h hb w))

def record (s : Radial.System Q Δ) (e : Bool) (a : Test Q c) :=
  Ward.packet s c (shape e a.f) (compact e a)

theorem joint_record (s : Radial.System Q Δ) (e h : Bool) (a b : Test Q c) :
    Cayley.joint Q c product (shape e a.f) (shape h b.f) =
      (⟪record s e a,record s h b⟫_ℝ : ℂ) := by
  rw [L2.inner_def]
  have hp : MeasurePreserving (fun ω => gain Q • ω) Q.toMeasure
      (Equator.Rigid.normalizedLaw Q).toMeasure := Sphere.scale_law Q (gain Q)
  have hu := L2.integrable_inner (𝕜 := ℝ) (record s e a) (record s h b)
  let F (z : Field 2) := ⟪record s e a z,record s h b z⟫_ℝ
  have hm : AEStronglyMeasurable F (Measure.map (fun z => gain Q • z) Q.toMeasure) := by
    rw [hp.map_eq]
    exact hu.aestronglyMeasurable
  have hi := integral_map hp.measurable.aemeasurable hm
  rw [hp.map_eq] at hi
  change _ = ((∫ z, F z ∂(Equator.Rigid.normalizedLaw Q).toMeasure : ℝ) : ℂ)
  rw [hi,← integral_complex_ofReal]
  refine integral_congr_ae ?_
  filter_upwards [Ward.packet_pull s c _ (compact e a),Ward.packet_pull s c _ (compact h b)]
    with w h₁ h₂
  change _ = (⟪record s e a (gain Q • w),record s h b (gain Q • w)⟫_ℝ : ℂ)
  rw [record,record,h₁,h₂,Real.inner_apply,product]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Channel
end
