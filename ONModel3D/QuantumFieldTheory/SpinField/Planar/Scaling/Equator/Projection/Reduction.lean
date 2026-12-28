module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Score
public import UniqueCFT.Analysis.Modular.Generation.Motion

/-!
# Reduction of the Tomita graph to the one-leg sector

Real projection equality for imaginary multiples of a set of local
sources extends by complex cyclicity. The adjoint intertwining identity
then supplies the reverse graph inclusion needed for modular motion.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection

open UniqueCFT.Modular ClosedSubmodule Complex
open scoped InnerProductSpace

variable {H E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]

private theorem eq_of_complex_span (A B : H →L[ℝ] E) {C : Set H}
    (hd : Dense (Submodule.span ℂ C : Set H))
    (h : ∀ x ∈ C, A x = B x) (hi : ∀ x ∈ C, A (I • x) = B (I • x)) (x : H) :
    A x = B x := by
  refine closure_minimal ?_ (isClosed_eq A.continuous B.continuous) (hd x)
  intro y hy
  suffices ∀ z : ℂ, A (z • y) = B (z • y) by simpa using this 1
  change y ∈ Submodule.span ℂ C at hy
  induction hy using Submodule.span_induction with
  | mem y hy =>
    intro z
    rw [← Complex.re_add_im z, add_smul, mul_smul, Complex.coe_smul, Complex.coe_smul,
      map_add, map_add, map_smul A z.re, map_smul A z.im, map_smul B z.re, map_smul B z.im,
      h y hy, hi y hy]
  | zero => simp
  | add x y _ _ hx hy =>
    intro z
    rw [smul_add, map_add, map_add, hx, hy]
  | smul c y _ hy =>
    intro z
    rw [← mul_smul, hy]

variable [CompleteSpace H] [CompleteSpace E] {S : StandardSubspace H}
    {T : StandardSubspace E} {U : H →L[ℂ] E}

/-- The ambient real projection restricts to the intrinsic one. -/
def Reduces (U : H →L[ℂ] E) (S : StandardSubspace H) (T : StandardSubspace E) : Prop :=
  ∀ x, proj T.toClosedSubmodule (U x) = U (proj S.toClosedSubmodule x)

theorem Reduces.of_source (hu : ∀ y ∈ S.toClosedSubmodule, U y ∈ T.toClosedSubmodule)
    {C : Set H} (hc : C ⊆ S.toClosedSubmodule)
    (hd : Dense (Submodule.span ℂ C : Set H))
    (hi : ∀ x ∈ C, proj T.toClosedSubmodule (U (I • x)) =
      U (proj S.toClosedSubmodule (I • x))) : Reduces U S T := by
  apply eq_of_complex_span ((proj _).comp (U.restrictScalars ℝ))
    ((U.restrictScalars ℝ).comp (proj _)) hd _ hi
  intro x hx
  change proj T.toClosedSubmodule (U x) = U (proj S.toClosedSubmodule x)
  rw [proj_eq_self.mpr (hu _ (hc hx)), proj_eq_self.mpr (hc hx)]

/-- The one-sided comparison against all self-adjoint trials suffices.
Only the smaller family of sources must be complex cyclic. -/
theorem Reduces.of_score (V : H →ₗᵢ[ℂ] E) {D C : Set H} {P : Set E}
    (hD : closure D = (S.toClosedSubmodule : Set H))
    (hP : closure P = (T.toClosedSubmodule : Set E))
    (hu : ∀ y ∈ D, V y ∈ T.toClosedSubmodule)
    (hc : C ⊆ D) (hd : Dense (Submodule.span ℂ C : Set H))
    (h : ∀ x ∈ C, ∀ y ∈ P, score (V (I • x)) y ≤ optimum (I • x) D) :
    Reduces V.toContinuousLinearMap S T := by
  have hm : ∀ y ∈ S.toClosedSubmodule, V y ∈ T.toClosedSubmodule := by
    intro y hy
    have hy' : y ∈ closure D := hD.symm ▸ hy
    exact closure_minimal (fun _ hz => hu _ hz)
      (T.toClosedSubmodule.isClosed.preimage V.continuous) hy'
  have hc' : C ⊆ (S.toClosedSubmodule : Set H) := hD ▸ hc.trans subset_closure
  exact Reduces.of_source hm hc' hd fun x hx => (no_gain_iff V hm _ hD hP).mp (h x hx)

theorem Reduces.maps (h : Reduces U S T) {x : H} (hx : x ∈ S.toClosedSubmodule) :
    U x ∈ T.toClosedSubmodule := by
  rw [← proj_eq_self, h x, proj_eq_self.mpr hx]

theorem Reduces.adjoint (h : Reduces U S T) : Reduces U.adjoint T S := by
  intro y
  apply ext_inner_left ℝ
  intro x
  rw [← proj_symm, inner_real_eq_re_inner, inner_real_eq_re_inner,
    ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right,
    ← h x, ← inner_real_eq_re_inner, ← inner_real_eq_re_inner, proj_symm]

theorem Reduces.graph (h : Reduces U S T) (x y : H) (hxy : Graph S x y) :
    Graph T (U x) (U y) := by
  refine ⟨by rw [← map_add]; exact h.maps hxy.1, ?_⟩
  obtain ⟨v, hv, he⟩ := mem_mulI_iff.mp hxy.2
  rw [← map_sub, he, map_smul]
  exact mulI_mem (h.maps hv)

/-- Both inclusions concern the actual domains of the Tomita involutions. -/
theorem Reduces.motion (h : Reduces U S T) (t : ℝ) (x : H) :
    U (motion S t x) = motion T t (U x) :=
  motion_of_graph_pair S T U U h.graph h.adjoint.graph t x

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection
end
