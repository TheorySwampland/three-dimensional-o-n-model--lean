module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Report.Mixed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Report.Chain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law.Design

/-! The transformation of the measured scores contracts with
the transformation of the affine weights in all probe slots. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Report

open Critical MeasureTheory Stress Stress.Fixed.Construction
open Stress.Fixed.Construction.Mesh
open Stress.Fixed.Construction.Posterior (Axis)
open Stress.Shear.Net.Law (Table)
open scoped Classical

variable {I : Type} [Fintype I] {μ : FieldLaw 2}
    {T U : Table I} {c B : ℝ} {n : ℕ}
    {θ : Field 2 ≃ᵐ Field 2} {Q : Tensor}
    (hQ : Q.transpose * Q = 1)
    (he : U.root = T.root) (hp : ∀ i, U.pos i = Q.mulVec (T.pos i))
    (hθ : MeasurePreserving θ μ.toMeasure μ.toMeasure)
    (hs : ∀ i j ω, T.S (i,j) (θ ω) = U.S (i,j) ω)
    (hv : ∀ i b j ω, T.V i b j (θ ω) = ∑ d, frame Q b d * U.V i d j ω)
    (ht : T.Valid μ c B) (hu : U.Valid μ c B)

include hQ he hp in
omit [Fintype I] in
theorem included (M : ℝ) (i : Fin n → I) :
    Grid.Included U.layout M n i ↔ Grid.Included T.layout M n i := by
  simp only [Grid.Included,Table.layout,he,hp,← Matrix.mulVec_sub,
    Geometry.interaction_radius,Geometry.radius_mulVec hQ]

include hQ he hp hθ hs hv ht hu

theorem layer_frame (hn : 2 ≤ n) (hn' : n ≤ 3) (A : Tensor) (M : ℝ) (ω : Field 2) :
    T.layer μ M (Response.Root.affine A T.layout) n (θ ω) =
    U.layer μ M (Response.Root.affine (Q*A*Q.transpose) U.layout) n ω := by
  unfold Table.layer
  refine congrArg (_ * ·) (Finset.sum_congr rfl fun i _ => ?_)
  rw [if_congr (included hQ he hp M i) rfl rfl]
  split
  · simp_rw [fun b => read_frame hθ hs hv ht hu hn hn' i b ω,Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => ?_
    have hx : U.layout.pos ∘ i = fun j => Q.mulVec ((T.layout.pos ∘ i) j) :=
      funext fun j => hp (i j)
    simp only [Response.Root.affine,hx,← frame_weight hQ n A (T.layout.pos ∘ i) d,Finset.sum_mul]
    exact Finset.sum_congr rfl fun b _ => by rw [mul_left_comm,← mul_assoc]
  rfl

theorem root_frame (A : Tensor) (M : ℝ) (ω : Field 2) :
    T.rootRead μ M (Response.Root.affine A T.layout) (θ ω) =
    U.rootRead μ M (Response.Root.affine (Q*A*Q.transpose) U.layout) ω := by
  rw [Table.rootRead,Table.rootRead,
    layer_frame hQ he hp hθ hs hv ht hu le_rfl (by decide),
    layer_frame hQ he hp hθ hs hv ht hu (by decide) le_rfl]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Report
