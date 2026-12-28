module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Lift

/-! Locality can be tested on the original exterior states. The
scalar test compares against the matrix element in the reference
state, leaving the exterior Gram factor unchanged. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Extension

open scoped RealInnerProductSpace
open ContinuousLinearMap (adjoint adjoint_inner_left adjoint_inner_right)

variable {F G H : Type*}
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (B : Extension G H)

theorem project_act {W : G →L[ℝ] H} (hW : ProductState B.act W)
    (A : G →L[ℝ] G) (z : H) :
    adjoint W (B.act A z) = A (adjoint W z) := by
  refine ext_inner_right ℝ fun y => ?_
  rw [adjoint_inner_left,← adjoint_inner_right,B.dual,hW,
    ← adjoint_inner_left W,adjoint_inner_right]

theorem local_act (A : G →L[ℝ] G) : B.Local (B.act A) := by
  intro W hW x
  rw [hW,B.project_act B.reference]

theorem reduce_act (A : G →L[ℝ] G) : B.reduce (B.act A) = A := by
  refine ContinuousLinearMap.ext fun v => ?_
  change adjoint B.base.toContinuousLinearMap (B.act A (B.base v)) = A v
  rw [B.project_act B.reference,B.return_base]

theorem norm_act (A : G →L[ℝ] G) : ‖B.act A‖ = ‖A‖ := by
  refine (B.norm A).antisymm ?_
  simpa only [B.reduce_act] using B.norm_reduce (B.act A)

variable {W : F → G →L[ℝ] H} {T : H →L[ℝ] H}
    (hW : ∀ f, ProductState B.act (W f))
    (htotal : ∀ z : H, (∀ f x, ⟪z,W f x⟫ = 0) → z = 0)
include hW htotal

theorem act_of_products {A : G →L[ℝ] G}
    (h : ∀ f x, T (W f x) = W f (A x)) : B.act A = T := by
  have he : adjoint (B.act A) = adjoint T := by
    refine ContinuousLinearMap.ext fun z => sub_eq_zero.mp (htotal _ fun f x => ?_)
    rw [inner_sub_left,adjoint_inner_left,adjoint_inner_left,hW f,h,sub_self]
  simpa only [ContinuousLinearMap.adjoint_adjoint] using congrArg adjoint he

theorem local_of_products {A : G →L[ℝ] G}
    (h : ∀ f x, T (W f x) = W f (A x)) : B.Local T := by
  rw [← B.act_of_products hW htotal h]
  exact B.local_act A

theorem local_iff_gram {k : F → F → ℝ}
    (hgram : ∀ f g x y, ⟪W f x,W g y⟫ = ⟪x,y⟫ * k f g) :
    B.Local T ↔ ∀ f g x y, ⟪T (W f x),W g y⟫ = ⟪T (B.base x),B.base y⟫ * k f g := by
  have hb (x y : G) : ⟪B.reduce T x,y⟫ = ⟪T (B.base x),B.base y⟫ :=
    adjoint_inner_left B.base.toContinuousLinearMap y (T (B.base x))
  constructor
  · intro ht f g x y
    have hx := hW f (B.reduce T) x
    rw [B.exact_of_local ht] at hx
    rw [hx,hgram,hb]
  · intro h
    refine B.local_of_products hW htotal (A := B.reduce T) fun f x =>
      sub_eq_zero.mp (htotal _ fun g y => ?_)
    rw [inner_sub_left,h,hgram,hb,sub_self]

/-- It suffices to compare matrix elements on continuous square tests
or any dense family of vectors in the square. -/
theorem local_iff_dense {k : F → F → ℝ}
    (hgram : ∀ f g x y, ⟪W f x,W g y⟫ = ⟪x,y⟫ * k f g)
    {ι : Type*} {v : ι → G} (hv : DenseRange v) :
    B.Local T ↔ ∀ f g i j, ⟪T (W f (v i)),W g (v j)⟫ =
      ⟪T (B.base (v i)),B.base (v j)⟫ * k f g := by
  rw [B.local_iff_gram hW htotal hgram]
  refine ⟨fun h f g i j => h f g _ _,fun h f g x y => ?_⟩
  refine hv.induction_on (p := fun x =>
    ⟪T (W f x),W g y⟫ = ⟪T (B.base x),B.base y⟫ * k f g) x
      (isClosed_eq (by fun_prop) (by fun_prop)) fun i => ?_
  exact hv.induction_on (p := fun y =>
    ⟪T (W f (v i)),W g y⟫ = ⟪T (B.base (v i)),B.base y⟫ * k f g) y
      (isClosed_eq (by fun_prop) (by fun_prop)) (h f g i)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Extension
