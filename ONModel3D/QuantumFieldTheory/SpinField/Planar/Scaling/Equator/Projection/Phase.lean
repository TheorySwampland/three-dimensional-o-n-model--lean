module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Leg
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Gain
public import UniqueCFT.Analysis.Modular.Conjugation

/-!
# Equivalent tests for the real projection

The symplectic-complement test uses the intrinsic polar conjugation
of the one-leg standard space. The weighted test only pairs the residual
against individual words in a list with dense real span.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection

open Critical QFTInfra.Foundation QFTInfra.WightmanAxiom UniqueCFT.Modular ClosedSubmodule Complex
open scoped InnerProductSpace

variable {H E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {S : StandardSubspace H} {T : StandardSubspace E} {V : H →L[ℂ] E}

/-- For the forward inclusion, projecting the ambient real subspace back
into the intrinsic one is equivalent to reduction. -/
theorem reduces_iff_adjoint (hu : ∀ z ∈ S.toClosedSubmodule, V z ∈ T.toClosedSubmodule) :
    Reduces V S T ↔ ∀ y ∈ T.toClosedSubmodule, V.adjoint y ∈ S.toClosedSubmodule := by
  refine ⟨fun h _ hy => h.adjoint.maps hy, fun h x => ?_⟩
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero (hu _ (proj_mem _ _))
  intro y hy
  rw [← map_sub, inner_real_eq_re_inner, ← ContinuousLinearMap.adjoint_inner_right,
    ← inner_real_eq_re_inner]
  exact Submodule.starProjection_inner_eq_zero _ _
    (show V.adjoint y ∈ S.toClosedSubmodule.toSubmodule from h y hy)

theorem reduces_iff_symplectic (hu : ∀ z ∈ S.toClosedSubmodule, V z ∈ T.toClosedSubmodule) :
    Reduces V S T ↔
      ∀ z ∈ S.toClosedSubmodule.symplComp, V z ∈ T.toClosedSubmodule.symplComp := by
  rw [reduces_iff_adjoint hu]
  constructor
  · intro h z hz
    refine mem_symplComp_iff.mpr fun y hy => ?_
    rw [← ContinuousLinearMap.adjoint_inner_left]
    exact mem_symplComp_iff.mp hz _ (h y hy)
  · intro h y hy
    rw [← symplComp_symplComp_eq (S := S.toClosedSubmodule)]
    refine mem_symplComp_iff.mpr fun z hz => ?_
    rw [ContinuousLinearMap.adjoint_inner_right, ← inner_conj_symm, conj_im,
      mem_symplComp_iff.mp (h z hz) _ hy, neg_zero]

theorem reduces_iff_phase (hu : ∀ z ∈ S.toClosedSubmodule, V z ∈ T.toClosedSubmodule)
    {D : Set H} (hD : closure D = (S.toClosedSubmodule : Set H))
    {P : Set E} (hP : closure P = (T.toClosedSubmodule : Set E)) :
    Reduces V S T ↔ ∀ x ∈ D, ∀ y ∈ P, (⟪y, V (polar S x)⟫_ℂ).im = 0 := by
  rw [reduces_iff_symplectic hu]
  constructor
  · intro h x hx y hy
    have hx' : x ∈ (S.toClosedSubmodule : Set H) := hD ▸ (subset_closure hx : x ∈ closure D)
    have hy' : y ∈ (T.toClosedSubmodule : Set E) := hP ▸ (subset_closure hy : y ∈ closure P)
    exact mem_symplComp_iff.mp (h _ (polar_mem hx')) _ hy'
  · intro h z hz
    have hm : polar S z ∈ closure D := by
      rw [hD]
      exact polar_mem_iff.mp (by rw [polar_twice]; exact hz)
    rw [← polar_twice S z]
    refine closure_minimal ?_ (T.toClosedSubmodule.symplComp.isClosed.preimage
      (V.continuous.comp (polar S).continuous)) hm
    intro x hx
    refine mem_symplComp_iff.mpr fun y hy => ?_
    have hc : IsClosed {y : E | (⟪y, V (polar S x)⟫_ℂ).im = 0} :=
      isClosed_eq (by fun_prop) continuous_const
    exact closure_minimal (fun _ hy => h x hx _ hy) hc (hP.symm ▸ hy)

namespace Sector

variable {J : JointField 2 E (Fin 2)} {M : VonNeumannAlgebra E} {D D₀ : Set (Point 2)}
    (A : Sector J D H) (hM : Cyclic M J.vacuum.val) (hM' : Cyclic M.commutant J.vacuum.val)
    (hp : Pulses J M D)

include hp

omit [CompleteSpace H] in
theorem maps (x : H) (hx : x ∈ A.space.toClosedSubmodule) :
    A.embed x ∈ localSpace M J.vacuum.val := by
  have hx' : x ∈ closure (windows A.vector D) := A.full.symm ▸ hx
  refine closure_minimal ?_ ((localSpace M J.vacuum.val).isClosed.preimage A.embed.continuous) hx'
  rintro _ ⟨f, hf, rfl⟩
  change A.embed (A.vector f) ∈ localSpace M J.vacuum.val
  rw [A.apply f hf]
  exact hp.leg_mem 0 hf

theorem phase {P : Set E} (hP : closure P = (localSpace M J.vacuum.val : Set E)) :
    Reduces A.embed.toContinuousLinearMap A.space (standard hM hM') ↔
      ∀ f, Inside D f → ∀ y ∈ P, (⟪y, A.embed (polar A.space (A.vector f))⟫_ℂ).im = 0 := by
  rw [reduces_iff_phase (A.maps hp) A.full hP]
  exact Set.forall_mem_image

/-- An arbitrary positive summable weighting of a total list gives the
same vanishing criterion. -/
theorem weighted {ι : Type*} (Y : ι → E) {w : ι → ℝ}
    (hw : Summable w) (hw' : ∀ i, 0 < w i)
    (hY : closure (Submodule.span ℝ (Set.range Y) : Set E) =
      (localSpace M J.vacuum.val : Set E))
    (hD : D₀ ⊆ D) (hd : Dense (Submodule.span ℂ (windows A.vector D₀) : Set H)) :
    Reduces A.embed.toContinuousLinearMap A.space (standard hM hM') ↔
      ∀ f, Inside D₀ f →
        (∑' i, w i * gain A.embed A.space.toClosedSubmodule (A.vector f) (Y i)) = 0 := by
  simp_rw [weighted_projection_iff A.embed A.space.toClosedSubmodule _ Y hw hw' hY (A.maps hp)]
  constructor
  · exact fun h f _ => h _
  · intro h
    refine Reduces.of_source (A.maps hp) ?_ hd ?_
    · rintro _ ⟨f, hf, rfl⟩
      rw [← A.full]
      exact subset_closure ⟨f, ⟨hf.1, hf.2.trans hD⟩, rfl⟩
    · rintro _ ⟨f, hf, rfl⟩
      exact h f hf

end Sector
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection
end
