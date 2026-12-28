module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Reduction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Pulse

/-!
# The first magnetic sector of a joint field

The variational test is expressed entirely in ambient vacuum vectors.
The one-leg Hilbert space may be realized independently, with its own
standard real subspace and an isometric map into the joint vacuum space.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection

open Critical QFTInfra.Foundation QFTInfra.WightmanAxiom UniqueCFT.Modular Complex

variable {H E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {J : JointField 2 E (Fin 2)} {D D₀ : Set (Point 2)}

theorem optimum_image (V : H →ₗᵢ[ℂ] E) (x : H) (A : Set H) :
    optimum (V x) (V '' A) = optimum x A := by
  apply congrArg sSup
  ext r
  constructor
  · rintro ⟨⟨_, y, hy, rfl⟩, rfl⟩
    exact ⟨⟨y, hy⟩, (score_isometry V x y).symm⟩
  · rintro ⟨⟨y, hy⟩, rfl⟩
    exact ⟨⟨V y, Set.mem_image_of_mem _ hy⟩, score_isometry V x y⟩

def windows (v : RealTest → H) (D : Set (Point 2)) : Set H :=
  v '' {f | Inside D f}

/-- Only the first component is used for the source and the linear trials.
The set of self-adjoint trial vectors may involve both components. -/
def NoGain (J : JointField 2 E (Fin 2)) (D D₀ : Set (Point 2)) (P : Set E) : Prop :=
  ∀ f, Inside D₀ f → ∀ y ∈ P,
    score (I • leg J 0 f) y ≤ optimum (I • leg J 0 f) (windows (leg J 0) D)

/-- A one-leg realization of the two-point function. -/
structure Sector (J : JointField 2 E (Fin 2)) (D : Set (Point 2))
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] where
  space : StandardSubspace H
  vector : RealTest → H
  embed : H →ₗᵢ[ℂ] E
  apply : ∀ f, Inside D f → embed (vector f) = leg J 0 f
  full : closure (windows vector D) = (space.toClosedSubmodule : Set H)

namespace Sector

variable (A : Sector J D H)

theorem image : A.embed '' windows A.vector D = windows (leg J 0) D := by
  rw [windows, windows, Set.image_image]
  exact Set.EqOn.image_eq (fun f hf => A.apply f hf)

/-- Without a restriction on the sources, cyclicity is automatic. -/
theorem cyclic : Dense (Submodule.span ℂ (windows A.vector D) : Set H) := by
  let L := Submodule.span ℂ (windows A.vector D)
  let R : ClosedSubmodule ℝ H := ⟨(L.restrictScalars ℝ).topologicalClosure, isClosed_closure⟩
  have hm : A.space.toClosedSubmodule ≤ R := by
    intro x hx
    have hx' : x ∈ closure (windows A.vector D) := A.full.symm ▸ hx
    exact closure_mono (Submodule.subset_span (R := ℂ)) hx'
  have h : A.space.toClosedSubmodule ⊔ A.space.toClosedSubmodule.mulI ≤ R := by
    refine sup_le hm ?_
    intro x hx
    obtain ⟨y, hy, rfl⟩ := mem_mulI_iff.mp hx
    exact L.topologicalClosure.smul_mem I (hm hy)
  rw [A.space.IsCyclic] at h
  exact fun x => h (show x ∈ (⊤ : ClosedSubmodule ℝ H) from trivial)

variable [CompleteSpace H] [CompleteSpace E] {M : VonNeumannAlgebra E}

/-- Comparison with dense self-adjoint tests gives reduction for the
canonical modular subspace of the whole local algebra. -/
theorem reduces (hM : Cyclic M J.vacuum.val) (hM' : Cyclic M.commutant J.vacuum.val)
    (hp : Pulses J M D) (hD : D₀ ⊆ D)
    (hd : Dense (Submodule.span ℂ (windows A.vector D₀) : Set H))
    {P : Set E} (hP : closure P = (localSpace M J.vacuum.val : Set E))
    (h : NoGain J D D₀ P) :
    Reduces A.embed.toContinuousLinearMap A.space (standard hM hM') := by
  refine Reduces.of_score A.embed A.full hP ?_ ?_ hd ?_
  · rintro _ ⟨f, hf, rfl⟩
    rw [A.apply f hf]
    exact hp.leg_mem 0 hf
  · rintro _ ⟨f, hf, rfl⟩
    exact ⟨f, ⟨hf.1, hf.2.trans hD⟩, rfl⟩
  · rintro _ ⟨f, hf, rfl⟩ y hy
    rw [← optimum_image A.embed, A.image, map_smul,
      A.apply f ⟨hf.1, hf.2.trans hD⟩]
    exact h f hf y hy

end Sector
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection
end
