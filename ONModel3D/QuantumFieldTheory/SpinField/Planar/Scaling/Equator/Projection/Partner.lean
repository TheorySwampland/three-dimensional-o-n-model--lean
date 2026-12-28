module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Timelike
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Phase
public import UniqueCFT.Entropy.WordConjugation

/-!
# From one future phase to the real double-cone projection

The geometric inversion of a one-leg window can be given on pieces
away from the light cone. Only closed real spans of the resulting
partners are used, so the thin deleted band may be removed by a
one-leg norm approximation.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection

open Critical QFTInfra.Foundation QFTInfra.WightmanAxiom UniqueCFT.Modular Complex ClosedSubmodule
open UniqueCFT.Entropy.PulseWord.Algebra
open scoped InnerProductSpace BoundedContinuousFunction

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {J : JointField 2 E (Fin 2)} {M : VonNeumannAlgebra E} {D F : Set (Point 2)}
    {Δ : ℝ} {θ : Conjugation E}

theorem mirror {Ω : E} (hθ : θ.image M ≤ M) (hv : θ.act Ω = Ω)
    {x : E} (hx : x ∈ (localSpace M Ω).symplComp) :
    θ.act x ∈ (localSpace M Ω).symplComp := by
  refine mem_symplComp_iff.mpr fun y hy => ?_
  have hy' : θ.act y ∈ localSpace M Ω := by
    refine closure_minimal ?_ ((localSpace M Ω).isClosed.preimage θ.act.continuous) hy
    rintro _ ⟨A, ha, h, rfl⟩
    have hsa : IsSelfAdjoint (θ.push A) := by rw [IsSelfAdjoint, ← θ.push_star, h.star_eq]
    have hm := selfAdjoint_mem (hθ (θ.push_mem_image ha)) hsa Ω
    rw [θ.push_apply, hv] at hm
    exact hm
  rw [← θ.twice y, θ.inner_eq, ← inner_conj_symm, conj_im, mem_symplComp_iff.mp hx _ hy', neg_zero]

def partners (J : JointField 2 E (Fin 2)) (D F : Set (Point 2)) (Δ : ℝ) (θ : Conjugation E) :
    Set E :=
  windows (leg J 0) (exterior D) ∪ windows (fun f => phaseFactor Δ • leg J 0 f) F ∪
    windows (fun f => θ.act (phaseFactor Δ • leg J 0 f)) F

theorem partners_subset (hr : J.IsRegular) (hl : J.IsLocal) (ha : J.adjoint 0 = 0)
    (hθ : θ.image M ≤ M) (hv : θ.act J.vacuum.val = J.vacuum.val)
    (hd : (localSpace M J.vacuum.val : Set E) ⊆ closure (Submodule.span ℝ (trials J D) : Set E))
    (hf : ∀ f, Inside F f → phaseFactor Δ • leg J 0 f ∈ (localSpace M J.vacuum.val).symplComp) :
    closure (Submodule.span ℝ (partners J D F Δ θ) : Set E) ⊆
      ((localSpace M J.vacuum.val).symplComp : Set E) := by
  refine closure_minimal ?_ (ClosedSubmodule.isClosed _)
  refine SetLike.coe_subset_coe.mpr (Submodule.span_le.mpr ?_)
  rintro _ ((⟨f, h, rfl⟩ | ⟨f, h, rfl⟩) | ⟨f, h, rfl⟩)
  · exact symplectic_of_trials hd (spacelike_trial hr hl ha h)
  · exact hf f h
  · exact mirror hθ hv (hf f h)

namespace Sector

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A : Sector J D H)

/-- The one-leg inversion formula expressed after real smearing. -/
def Inverts (F : Set (Point 2)) (Δ : ℝ) (θ : Conjugation E) : Prop :=
  ∀ f, Inside D f → A.embed (polar A.space (A.vector f)) ∈
    closure (Submodule.span ℝ (partners J D F Δ θ) : Set E)

theorem reduces_of_future (hM : Cyclic M J.vacuum.val) (hM' : Cyclic M.commutant J.vacuum.val)
    (hp : Pulses J M D) (hr : J.IsRegular) (hl : J.IsLocal) (ha : J.adjoint 0 = 0)
    (hθ : θ.image M ≤ M) (hv : θ.act J.vacuum.val = J.vacuum.val)
    (hd : (localSpace M J.vacuum.val : Set E) ⊆ closure (Submodule.span ℝ (trials J D) : Set E))
    (hi : A.Inverts F Δ θ)
    (hf : ∀ f, Inside F f → phaseFactor Δ • leg J 0 f ∈ (localSpace M J.vacuum.val).symplComp) :
    Reduces A.embed.toContinuousLinearMap A.space (standard hM hM') := by
  refine (A.phase hM hM' hp (localSpace M J.vacuum.val).isClosed.closure_eq).mpr ?_
  intro f hf' y hy
  exact mem_symplComp_iff.mp (partners_subset hr hl ha hθ hv hd hf (hi f hf')) y hy

end Sector
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection
end
