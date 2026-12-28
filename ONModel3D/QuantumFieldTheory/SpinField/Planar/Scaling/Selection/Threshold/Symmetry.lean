module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Threshold.Transport

/-! Recover the active charges on a finite band from inclusion of
symmetry images. For a unitary symmetry `g` one can use the real
symmetric difference `2 - g - g⁻¹`, with scalar `2 - 2 Re χ(g)`. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Threshold

open Set
open scoped InnerProductSpace

/-- Real operators testing the symmetries. Only separation of the
individual occurring charges is needed. -/
structure Symmetries (P : Fiber) where
  Index : Type*
  difference : Index → P.E →ₗ[ℝ] P.E
  scalar : Index → P.Charge → ℝ
  symmetric : ∀ i, (difference i).IsSymmetric
  commute : ∀ i x, P.heat (difference i x) = difference i (P.heat x)
  fixes : ∀ i x, x ∈ P.magnetic → difference i x = 0
  diagonal : ∀ i χ x, P.project χ (difference i x) = scalar i χ • P.project χ x
  separates : ∀ χ, ∃ i, scalar i χ ≠ 0

namespace Symmetries

variable {P : Fiber} (A : Symmetries P)

/-- A single test vanishes exactly on the sum of the sectors where its
scalar vanishes and the magnetic space. -/
theorem difference_eq_zero_iff (i : A.Index) (x : P.E) :
    A.difference i x = 0 ↔ ∀ χ, A.scalar i χ ≠ 0 → P.project χ x = 0 := by
  constructor
  · intro he χ hχ
    have h := A.diagonal i χ x
    rw [he, map_zero] at h
    exact (smul_eq_zero.mp h.symm).resolve_left hχ
  · intro hx
    have hm : A.difference i x ∈ P.magnetic := by
      apply P.mem_magnetic.mpr
      intro χ
      rw [A.diagonal]
      by_cases hχ : A.scalar i χ = 0
      · rw [hχ, zero_smul]
      · rw [hx χ hχ, smul_zero]
    have h := A.symmetric i x (A.difference i x)
    rw [A.fixes i _ hm, inner_zero_right] at h
    exact inner_self_eq_zero.mp h

theorem magnetic_iff (x : P.E) :
    x ∈ P.magnetic ↔ ∀ i, A.difference i x = 0 := by
  refine ⟨fun hx i => A.fixes i _ hx, fun hx => P.mem_magnetic.mpr fun χ => ?_⟩
  obtain ⟨i, hi⟩ := A.separates χ
  exact (A.difference_eq_zero_iff i x).mp (hx i) χ hi

theorem mem_band (i : A.Index) {M : ℝ} {x : P.E} (hx : x ∈ band P.heat M) :
    A.difference i x ∈ band P.heat M := by
  suffices h : band P.heat M ≤ (band P.heat M).comap (A.difference i) from h hx
  refine iSup_le fun d y hy => level_le_band d.property ?_
  apply Module.End.mem_eigenspace_iff.mpr
  have he : P.heat y = Real.exp (-d.val) • y := Module.End.mem_eigenspace_iff.mp hy
  change P.heat (A.difference i y) = _
  rw [A.commute, he, map_smul]

end Symmetries

/-- Only each symmetry test of the moving law needs a representative
on the limiting band. The representatives need not match labels or
extend to a homomorphism of the full groups. -/
def BandMap.of_symmetries {P Q : Fiber} {M : ℝ}
    (A : Symmetries P) (B : Symmetries Q) (U : Q.E →ₗ[ℝ] P.E)
    (hinner : ∀ x ∈ band Q.heat M, ∀ y ∈ band Q.heat M, ⟪U x, U y⟫_ℝ = ⟪x, y⟫_ℝ)
    (honto : (band Q.heat M).map U = band P.heat M)
    (hsub : ∀ i : B.Index, ∃ j : A.Index, ∀ x ∈ band Q.heat M,
      U (B.difference i x) = A.difference j (U x)) : BandMap P Q M where
  move := U
  inner := hinner
  onto := honto
  active := {χ | ∃ i, A.scalar (hsub i).choose χ ≠ 0}
  fixed := by
    intro x hx
    rw [B.magnetic_iff]
    constructor
    · rintro h χ ⟨i, hi⟩
      apply (A.difference_eq_zero_iff _ _).mp _ χ hi
      rw [← (hsub i).choose_spec x hx, h i, map_zero]
    · intro h i
      have he : U (B.difference i x) = 0 := by
        rw [(hsub i).choose_spec x hx, A.difference_eq_zero_iff]
        exact fun χ hχ => h χ ⟨i, hχ⟩
      have hi := B.mem_band i hx
      have hn := hinner _ hi _ hi
      rw [he, inner_zero_left] at hn
      exact inner_self_eq_zero.mp hn.symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Threshold
