module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Channel.Entry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Scalar.Sign
import Mathlib.Tactic.FunProp

/-! A single spin reversal in the physical Gram matrix. The two magnetic insertions still use the same positive scalar tests. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Stabilizer.Centered

open Critical hiding halfTurn
open Critical.Interaction Filter MeasureTheory Real Set
open NonGaussian (betaChi)
open Planar.Recovery.Plane (space future)
open Selection.Letter.Packet.Field
open Equator.Rigid (normalizedKernel normalizedLaw)
open Uniqueness.Rank.Radial.Wall.Read (gain)
open Scalar (Test)
open Cayley (Far radial transform)
open Channel (record)
open scoped Topology InnerProductSpace

variable {ν : Collision.State} {S : LatticeFamily} {p : RealTest} {Q : FieldLaw 2}
    {Δ c : ℝ} {a b : Test Q c} {k : Keeps Q Level.Even.Sign.antipode}
    (s : Radial.System Q Δ) (ho : OrthogonalLaw (normalizedLaw Q))

open Planar.Recovery.Plane (reflected_complex mirror_preserving)
open Selection.Letter.Packet.Field.Plane (zeroMirror)

def product (x y : ℝ) : ℂ := ((exp (-x) * exp y : ℝ) : ℂ)

theorem measurable : Measurable (Function.uncurry product) := by
  change Measurable (fun z : ℝ × ℝ => ((exp (-z.1) * exp z.2 : ℝ) : ℂ))
  fun_prop

theorem entry (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hQ : Q ∈ clusterLaws ν S p) (k : Keeps Q Level.Even.Sign.antipode) (a b : Test Q c) :
    ⟪k.act a.wave,b.wave⟫_ℂ = Cayley.pairing Q c product a.f b.f := by
  have hn := law_ne_zero_of_second (cluster_unit hν hS hp hQ).2
  obtain ⟨l,ha,hl⟩ := hQ
  let z := mirror_preserving hν hS hl
  have hh {t : ℝ} (f : Test Q t) := lift_future f.finite
    ((Real.continuous_exp.measurable.comp
      (f.measurable (D := future) f.inside.2)).aestronglyMeasurable)
  rw [← a.reverse_wave k,Test.wave,Test.wave,expVector,expVector,
    ← reflected_complex hν hS ha hl hn (hh (a.reverse k)) (hh b),L2.inner_def]
  refine integral_congr_ae ?_
  have he : ⇑(Lp.compMeasurePreservingₗᵢ ℂ zeroMirror z (Level.lift (a.reverse k).finite)) =ᵐ[Q.toMeasure]
      fun w => (exp (Level.value (-c) a.f (zeroMirror w)):ℂ) :=
    (Lp.coeFn_compMeasurePreserving _ z).trans
      (z.quasiMeasurePreserving.ae_eq_comp (lift_ae (a.reverse k).finite))
  filter_upwards [he,lift_ae b.finite] with w hw hw'
  rw [hw,hw',Test.minus_value]
  simp [product,mul_comm,-Complex.ofReal_exp]

theorem joint (d : Scalar.Law Q c Δ) (ha : Far a) (hb : Far b) :
    Cayley.pairing Q c product (Channel.turn d false ha).f (Channel.turn d false hb).f =
      Cayley.joint Q c product (radial d a).f b.f := by
  refine Eq.trans ?_ (Channel.joint_transform d false false (radial d a) b product measurable)
  let f := (transform d (radial d a)).f
  let g := (transform d b).f
  refine Eq.trans ?_ ((d.tilts (-(π/2))).integral_comp (tiltField (-(π/2))).measurableEmbedding
    (fun w => product (Level.value c f w) (Level.value c g w)))
  exact integral_congr_ae (.of_forall fun w =>
    congrArg₂ product (Channel.reflected d false ha w) (Channel.plain d false hb w))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Stabilizer.Centered
end
