module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Mode.OffCentre
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Mode.Embedding

/-! Passing to a common enclosing chart multiplies a lowest physical coefficient by the radius to its own energy. The displacement of the centre makes no contribution. -/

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
    {l : Spacing}

attribute [local instance] InnerProductSpace.complexToReal
open ContinuousLinearMap (adjoint_inner_left)
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {j : space Q →ₗᵢ[ℂ] H} {x y : H} {s} (P : Embedding s d j)


def Transfer (P : Embedding s d j) (hw : l.val + ‖w‖ ≤ 1) (x y : H) : Prop :=
  ∀ (a : Test Q c) (ha : Far a), ⟪y,P.map (output s false ha)⟫_ℂ =
    ⟪x,P.map (output s false (exterior d hw ha))⟫_ℂ

variable [CompleteSpace H] {hw : l.val + ‖w‖ ≤ 1}

include h in
theorem Embedding.compare (ht : Transfer P hw x y) (hv : v ∈ core s c) :
    ⟪P.map.adjoint y,v⟫_ℝ =
      ⟪translate s h (margin hw) (P.map.adjoint x),v⟫_ℝ := by
  refine on_core s (A := innerSL ℝ (P.map.adjoint y))
    (B := innerSL ℝ (translate s h (margin hw) (P.map.adjoint x))) hv fun a ha => ?_
  change ⟪P.map.adjoint y,output s false ha⟫_ℝ =
    ⟪translate s h (margin hw) (P.map.adjoint x),output s false ha⟫_ℝ
  rw [exterior_read s h d hw ha,adjoint_inner_left,adjoint_inner_left,
    real_inner_eq_re_inner ℂ,real_inner_eq_re_inner ℂ]
  exact congrArg Complex.re (ht a ha)

include h in
theorem Embedding.real (ht : Transfer P hw x y) (hv : v ∈ core s c)
    (hl : Lowest v) (he : Eigen G₀ Δ m v) :
    (⟪y,P.map v⟫_ℂ).re = l.val^m * (⟪x,P.map v⟫_ℂ).re := by
  have hb : ⟪P.map.adjoint y,v⟫_ℝ = l.val^m * ⟪P.map.adjoint x,v⟫_ℝ :=
    (P.compare h ht hv).trans ((real_inner_comm ..).trans
      ((primary s h _ hl he _).trans (congrArg (l.val^m * ·) (real_inner_comm ..))))
  rw [adjoint_inner_left,adjoint_inner_left,real_inner_eq_re_inner ℂ,
    real_inner_eq_re_inner ℂ] at hb
  exact hb

include h in
theorem Embedding.primary (ht : Transfer P hw x y) (hv : v ∈ core s c)
    (hl : Lowest v) (he : Eigen G₀ Δ m v) :
    ⟪P.map v,y⟫_ℂ = l.val^m • ⟪P.map v,x⟫_ℂ := by
  have hr := P.real h ht hv hl he
  have ht' : Transfer P hw (Complex.I • x) (Complex.I • y) := by
    intro a ha
    rw [inner_smul_left,inner_smul_left,ht a ha]
  have hi := P.real h ht' hv hl he
  rw [inner_smul_left,inner_smul_left,Complex.conj_I,neg_mul,neg_mul,Complex.neg_re,Complex.neg_re,
    Complex.I_mul_re,Complex.I_mul_re,neg_neg,neg_neg] at hi
  rw [← inner_conj_symm (P.map v) y,← inner_conj_symm (P.map v) x]
  apply Complex.ext
  · rw [Complex.conj_re,Complex.smul_re,Complex.conj_re,smul_eq_mul,hr]
  rw [Complex.conj_im,Complex.smul_im,Complex.conj_im,smul_eq_mul,hi,mul_neg]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Mode
end
