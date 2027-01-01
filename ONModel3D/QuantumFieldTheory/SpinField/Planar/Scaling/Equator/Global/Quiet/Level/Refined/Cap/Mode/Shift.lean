module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Mode.Heat
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Interior.Move
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Annulus.Symmetry.Physical.Translation

/-! Transport between offset concentric charts. Testing against a lowest vector removes the translation exactly, before taking any limit in the enclosing radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Mode

open Critical Critical.Interaction Filter MeasureTheory Real Set Metric
open QFTInfra.Foundation (Point)
open Planar.Recovery.Plane (space future)
open Planar.Recovery.Plane.Footprint (planeLift)
open Scalar (Test)
open Pose (near)
open scoped Topology InnerProductSpace

variable {Q : FieldLaw 2} {c Δ T R r t : ℝ} {w : ℂ} {a : Test Q c} {d : Scalar.Law Q c Δ}
open NonGaussian (betaChi)
open Selection.Letter.Packet.Field
open Uniqueness.Rank.Radial.Wall.Read (gain)
open Channel (output record)
open Cayley (Far)
open Stress.Insertion.Radial (flow flow_symm UnitRadius)
open Plane.Vertex (Joint chart chart_outer chart_inside chart_inward)
variable (s : Radial.System Q Δ) (h : Joint Q)
local notation "E" => Uniqueness.Rank.Radial.Wall.Read.space Q Δ
local notation "fₜ" => flow (Stress.magneticExtension (Rigid.normalizedKernel Q)) Δ

open Plane.Vertex (unit affine preserving place realize)
open Rigid.Special.Interior (shift shift_ball)
open Annulus.Symmetry.Physical.Translation (radius_le exists_extension dense test_pair)
open Stress.Insertion.Radial (Eigen Lowest)
local notation "G₀" => Stress.magneticExtension (Rigid.normalizedKernel Q)
variable {m : ℝ} {u v : Uniqueness.Rank.Radial.Wall.Read.space Q Δ}
    {x : Point 2} {l : Spacing}

theorem shifted (x : Point 2) (l : Spacing) (F : Radial.Ambient Q) :
    Rigid.Special.Interior.shift s x (Plane.Vertex.place s 0 l F) = Plane.Vertex.place s x l F := by
  have hm := Annulus.move_preserving s.normalized x
  apply Lp.ext
  refine (Lp.coeFn_compMeasurePreserving _ hm).trans ?_
  refine (hm.quasiMeasurePreserving.ae_eq_comp
    (Lp.coeFn_compMeasurePreserving F (preserving s 0 l))).trans ?_
  refine EventuallyEq.trans (.of_forall fun ω => ?_)
    (Lp.coeFn_compMeasurePreserving F (preserving s x l)).symm
  change F (Plane.Vertex.affine Δ 0 l (Annulus.move x ω)) = F (Plane.Vertex.affine Δ x l ω)
  simp only [Plane.Vertex.affine,Function.comp_apply,Annulus.move_zero]

def insert (hx : l.val + radius x ≤ 1) (u : E) : Radial.interior Q 0 unit :=
  ⟨chart s h x l u,by
    change Plane.Vertex.place s x l (Plane.Vertex.realize s h u) ∈ _
    rw [← shifted s x l]
    exact shift_ball s hx (chart_inside s 0 l h u)⟩

def translate (hx : l.val + radius x ≤ 1) (u : E) :=
  Radial.inward s 0 unit (insert s h hx u)

theorem lowest (hx : l.val + radius x ≤ 1) (hv : Lowest v) (u : E) :
    ⟪v,translate s h hx u⟫_ℝ = ⟪v,fₜ l.val u⟫_ℝ := by
  let F : Radial.interior Q 0 l := ⟨_,chart_inside s 0 l h u⟩
  let F' : Radial.interior Q 0 unit := ⟨F.val,Stress.Shear.Net.Law.localSpace_mono _ _
    (radius_le (R := unit) hx) F.property⟩
  obtain ⟨L,hL⟩ := exists_extension s unit v
  let A := L.comp (Rigid.Special.Interior.shift s x).toContinuousLinearMap - L
  have ha : Radial.interior Q 0 l ≤ A.ker :=
    dense s x l A fun _ hb => sub_eq_zero.mpr (test_pair s hL hv hb hx)
  have he : L (Rigid.Special.Interior.shift s x F.val) = L F'.val := sub_eq_zero.mp (ha F.property)
  have hi : Rigid.Special.Interior.shift s x F.val = (insert s h hx u).val := shifted s x l _
  rw [hi,hL,hL] at he
  have hn : Radial.inward s 0 unit F' = fₜ l.val (Radial.inward s 0 l F) :=
    Radial.nested s 0 (r := l) (R := unit) (t := l) (one_mul _).symm
      (radius_le (R := unit) hx) F
  rw [hn,show Radial.inward s 0 l F = u from chart_inward s 0 l h u] at he
  exact he

theorem primary (hx : l.val + radius x ≤ 1)
    (hv : Lowest v) (he : Eigen G₀ Δ m v) (u : E) :
    ⟪v,translate s h hx u⟫_ℝ = l.val^m * ⟪v,u⟫_ℝ := by
  have ht : UnitRadius l.val := ⟨l.property,radius_le (R := unit) hx⟩
  rw [lowest s h hx hv,← flow_symm s.geometry.conformal s.geometry.bounded ht,he _ ht,
    real_inner_smul_left]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Mode
end
