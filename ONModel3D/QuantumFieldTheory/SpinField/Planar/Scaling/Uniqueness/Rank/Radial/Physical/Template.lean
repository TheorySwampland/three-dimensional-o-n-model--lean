module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Physical.Realization

/-!
# A physical window from magnetic template readings

The reference Hilbert space can include other sectors. Only the
symmetric preparations need matching physical representatives.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Projection.Family

open Submodule Set Module Module.End
open Selection.Threshold Selection.Threshold.Transport
open scoped InnerProductSpace

variable {X I : Type*} [TopologicalSpace X] {E : X → Type*}
    [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
    {T : ∀ x, E x →L[ℝ] E x} {C : ∀ x, Submodule ℝ (E x)} {u : ∀ x, I → E x}
    (h : Family T C u)

variable [∀ x, CompleteSpace (E x)] (F : X → Fiber) [∀ x, CompleteSpace (F x).E]
    (v : ∀ x, I → (F x).E)
    (hgram : ∀ x (n : ℕ), n ≤ 2 → ∀ i j,
      ⟪((F x).heat ^ n) (v x i),v x j⟫_ℝ = ⟪(T x ^ n) (u x i),u x j⟫_ℝ)
    (hmem : ∀ x i, v x i ∈ (F x).magnetic ⊓ (F x).invariant)
    (hsep : ∀ x, Separates (F x).cubic (v x))

include h hgram hmem hsep

theorem realization (x : X) :
    ∃ J : C x →ₗᵢ[ℝ] (F x).E, (∀ i, J (h.preparation x i) = v x i) ∧
      (∀ z, (F x).heat (J z) = J (h.sector x z)) ∧
      (∀ z, J z ∈ (F x).magnetic ⊓ (F x).invariant) ∧
      (F x).cubic ≤ (⊤ : Submodule ℝ (C x)).map J.toLinearMap := by
  let := (h.closed x).completeSpace_coe
  refine (h.sector_family.separates x).realization (h.sector_heat x).symmetric
    (fun n hn i j => ?_) (hmem x) (hsep x)
  rw [hgram x n hn]
  exact congrArg (fun z => ⟪z,u x j⟫_ℝ) (h.coe_power x n (h.preparation x i)).symm

theorem window_of_gram : Nonempty (Window F (ℕ × I)) := by
  choose J _ heat mem cover using h.realization F v hgram hmem hsep
  exact h.sector_family.window F J heat (fun x z _ => mem x z) cover

theorem multiplicity_of_gram (x : X) :
    (F x).multiplicity = finrank ℝ ↥(C x ⊓ level (T x) 3) := by
  choose J _ heat mem cover using h.realization F v hgram hmem hsep
  exact (multiplicity F J heat (fun x z _ => mem x z) cover x).trans (h.sector_rank x)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Projection.Family
end
