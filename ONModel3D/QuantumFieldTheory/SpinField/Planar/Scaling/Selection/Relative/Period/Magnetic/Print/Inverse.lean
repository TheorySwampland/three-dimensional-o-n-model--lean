module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Print.Gram
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Book.Inverse

/-! Invert the formal endpoint pairing using its ordinary right inverse. Every finite projection uses this one inverse. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Print

open Network.Flow
open Network.Flow.Mark
open Network.Flow.Mark.Book (key apply_entry)
open Speed.Depth.Radial.Magnetic.Word
open MvPowerSeries Matrix
open scoped Classical

variable {κ R J : Type} [Fintype κ] [CommRing R] [Algebra ℝ R]
    [CommRing J] [Algebra ℝ J] {F : Network.Flow.Frame κ}
    {L : Space R →ₗ[R] R} {U : Space J →ₗ[J] J} {φ : R →+* J}


theorem Aligned.dual (h : Aligned φ L U) {D : Module.End R (κ → R)}
    (hd : ∀ y, gram F L (D y) = y) (y : κ → J) :
    gram F U (change φ D y) = y := by
  apply of_product
  have h₁ := congrArg φ.mapMatrix (Book.entry_mul _ _ hd)
  rw [map_mul,map_one,h.gram_map] at h₁
  have he : Matrix.of (Book.entry (change φ D)) = φ.mapMatrix (Matrix.of (Book.entry D)) := by
    ext i j
    exact change_entry φ D i j
  rwa [he]

theorem Aligned.unique (h : Aligned φ L U)
    {D : Module.End R (κ → R)} {E : Module.End J (κ → J)}
    (hd : ∀ y, gram F L (D y) = y) (he : ∀ y, gram F U (E y) = y) :
    change φ D = E := by
  have h₁ := of_product _ _ (mul_eq_one_comm.mp (Book.entry_mul _ _ he))
  exact LinearMap.ext fun y => by rw [← h₁ (change φ D y),h.dual hd]

variable {ι : Type}

theorem Aligned.inverse {L : Space (MvPowerSeries ι ℝ) →ₗ[MvPowerSeries ι ℝ] MvPowerSeries ι ℝ}
    {U : Space ℝ →ₗ[ℝ] ℝ} (h : Aligned constantCoeff L U) {E : Module.End ℝ (κ → ℝ)}
    (he : ∀ y, gram F U (E y) = y) :
    ∃ D : Module.End (MvPowerSeries ι ℝ) (κ → MvPowerSeries ι ℝ),
      (∀ y, gram F L (D y) = y) ∧ change constantCoeff D = E := by
  let A := Matrix.of (Book.entry (gram F L))
  have hv : constantCoeff A.det * (Matrix.of (Book.entry E)).det = 1 := by
    rw [RingHom.map_det,← det_mul,h.gram_map,Book.entry_mul _ _ he,det_one]
  have hu : IsUnit A.det := isUnit_iff_constantCoeff.mpr
    ⟨⟨_,_,hv,(mul_comm ..).trans hv⟩,rfl⟩
  let D := (A⁻¹).mulVecLin
  have hd (y) : gram F L (D y) = y := by
    rw [← entries_apply]
    change A *ᵥ (A⁻¹ *ᵥ y) = _
    rw [mulVec_mulVec,mul_nonsing_inv A hu,one_mulVec]
  exact ⟨D,hd,h.unique hd he⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Print
end
