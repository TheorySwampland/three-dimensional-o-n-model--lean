module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Stabilizer.Centered.Entry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Annulus.Symmetry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Compare.Parity

/-! The same reversal acts on the normalized field and on the radial reading of an interior vector. -/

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

open Annulus.Symmetry (halfTurn action)
local notation "A" => action s ho halfTurn
local notation "E" => Uniqueness.Rank.Radial.Wall.Read.space Q Δ
open Recovery.Letter.Restart.Symmetry (point point_linear spin spin_component)
open Selection.Meet.Restart.Tagged
open Annulus.Symmetry (pull pull_reflected action_radial)
open Uniqueness.Rank.Radial.Wall.Read (equal_of_reads)

theorem component (f : RealTest) (ω : Field 2) :
    Omit.transform halfTurn ω (componentTest 0 f) = -ω (componentTest 0 f) := by
  have he : Omit.spatial halfTurn.1 (Omit.internal halfTurn.2 (componentTest (N := 2) 0 f)) =
      -(componentTest (N := 2) 0 f) := by
    refine SchwartzMap.ext fun y => ?_
    obtain ⟨x,rfl⟩ := (point halfTurn.1).surjective y
    change spin halfTurn.2
      (componentTest (N := 2) 0 f ((point_linear halfTurn.1).symm (point_linear halfTurn.1 x))) =
      -componentTest (N := 2) 0 f (point halfTurn.1 x)
    rw [LinearIsometryEquiv.symm_apply_apply]
    erw [spin_component halfTurn.2 0 f x,show halfTurn.1 = 1 from rfl,map_one]
    exact neg_one_smul ℝ _
  exact (congrArg ω he).trans (map_neg ω _)

theorem pulled (a : Test Q c) (k : Keeps Q Level.Even.Sign.antipode) :
    pull s ho halfTurn (record s false a) = record s false (a.reverse k) := by
  have hm := transform_ae s.normalized ho halfTurn
  apply Lp.ext
  refine (Lp.coeFn_compMeasurePreserving _ hm).trans
    ((hm.quasiMeasurePreserving.ae_eq_comp (Ward.packet_ae s c _ a.support)).trans ?_)
  refine Filter.EventuallyEq.trans ?_ (Ward.packet_ae s (-c) _ a.support).symm
  refine .of_forall fun ω => ?_
  change exp (c / gain Q * Omit.transform halfTurn ω (componentTest 0 a.f)) =
    exp (-c / gain Q * ω (componentTest 0 a.f))
  rw [component,mul_neg,neg_div,neg_mul]

theorem inward {r : Spacing} (x y : Radial.interior Q 0 r)
    (h : pull s ho halfTurn x.val = y.val) :
    Radial.inward s 0 r y = A (Radial.inward s 0 r x) := by
  apply (A).symm.injective
  rw [LinearIsometryEquiv.symm_apply_apply]
  apply equal_of_reads s.geometry.conformal
  intro w
  rw [LinearIsometryEquiv.inner_map_eq_flip,LinearIsometryEquiv.symm_symm,action_radial,
    real_inner_smul_right,← Radial.inward_inner,← Radial.inward_inner,
    ← real_inner_smul_right,← pull_reflected s ho,← h]
  exact (pull s ho halfTurn).inner_map_map _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Stabilizer.Centered
end
