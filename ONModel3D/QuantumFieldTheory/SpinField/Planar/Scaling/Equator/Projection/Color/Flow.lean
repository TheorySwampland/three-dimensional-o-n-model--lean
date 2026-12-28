module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Magnetic
import UniqueCFT.Analysis.Modular.Smooth
import UniqueCFT.Conformal.Modular.Generation

/-!
# Transport using symmetry of the comparison set

The internal isometry need only exchange the two selected legs and
preserve the set of trial vectors. The ambient modular action is the
same for both transported copies of the one-leg space.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Sector

open Critical QFTInfra.Foundation QFTInfra.WightmanAxiom UniqueCFT.Modular Filter Complex
open ConformalFieldTheory.Ward (PreservesOn)
open scoped Topology

variable {H E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {J : JointField 2 E (Fin 2)} {M : VonNeumannAlgebra E} {D D₀ U : Set (Point 2)}
    {W : JointDistribution 2 (Fin 2)} {P : Set E} {T : ℝ → RealTest → RealTest}
    (S : Sector J D H) (hM : Cyclic M J.vacuum.val) (hM' : Cyclic M.commutant J.vacuum.val)
    (hp : Pulses J M D) (hD : D₀ ⊆ D)
    (hd : Dense (Submodule.span ℂ (windows S.vector D₀) : Set H))
    (hP : (localSpace M J.vacuum.val : Set E) ⊆ closure P) (h : NoGain J D D₀ P)

include S hM hM' hp hD hd hP h

theorem reduces_color (a : Fin 2) (R : E →ₗᵢ[ℂ] E)
    (h₀ : ∀ f, R (leg J 0 f) = leg J a f) (ha : ∀ f, R (leg J a f) = leg J 0 f)
    (hr : Set.MapsTo R P P) :
    Reduces (R.comp S.embed).toContinuousLinearMap S.space (standard hM hM') := by
  refine Reduces.of_score (R.comp S.embed) S.full (localSpace M _).isClosed.closure_eq
    ?_ ?_ hd ?_
  · rintro _ ⟨f, hf, rfl⟩
    change R (S.embed (S.vector f)) ∈ localSpace M J.vacuum.val
    rw [S.apply _ hf, h₀]
    exact hp.leg_mem _ hf
  · rintro _ ⟨f, hf, rfl⟩
    exact ⟨f, ⟨hf.1, hf.2.trans hD⟩, rfl⟩
  · rintro _ ⟨f, hf, rfl⟩ y hy
    have hy' : R y ∈ closure P := by
      change y ∈ R ⁻¹' closure P
      refine closure_minimal ?_ (isClosed_closure.preimage R.continuous) (hP hy)
      exact fun _ hx => subset_closure (hr hx)
    change score (R (S.embed (I • S.vector f))) y ≤ _
    rw [← optimum_image S.embed, S.image, map_smul, S.apply f ⟨hf.1, hf.2.trans hD⟩,
      map_smul, h₀, ← score_isometry R, map_smul, ha]
    exact (h.of_dense (Set.Subset.refl (closure P))) f hf _ hy'

theorem preserves_color (hw : J.Represents W)
    (hc : ∀ a, ∃ R : E →ₗᵢ[ℂ] E, (∀ f, R (leg J 0 f) = leg J a f) ∧
      (∀ f, R (leg J a f) = leg J 0 f) ∧ Set.MapsTo R P P)
    (hu : U ⊆ D) (ht : S.Evolves T U) {n : ℕ} (l : Fin n → Fin 2) :
    PreservesOn T (W n l) U := by
  intro f hf hs
  have hf' (i) : Inside D (f i) := ⟨hf i, (hs i).trans hu⟩
  filter_upwards [eventually_all.mpr (fun i => ht (f i) ⟨hf i, hs i⟩)] with t hflow
  refine hp.invariant hM' ((smoothCore hM hM').automorphism t) (unitary_vacuum hM hM' t)
    hw l f (T t ∘ f) hf' (fun i => (hflow i).1) ?_
  intro i
  obtain ⟨R, h₀, ha, hr⟩ := hc (l i)
  have hred := S.reduces_color hM hM' hp hD hd hP h (l i) R h₀ ha hr
  have he : R (S.embed (motion S.space t (S.vector (f i)))) =
      motion (standard hM hM') t (R (S.embed (S.vector (f i)))) := hred.motion t _
  rw [(hflow i).2, S.apply _ (hflow i).1, S.apply _ (hf' i), h₀, h₀] at he
  exact he.symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Sector
end
