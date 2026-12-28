module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Normal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Mirror
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Trim.Definition
import MaximalCorrelation.Axis

/-!
# A pair of perpendicular odd mirrors

The shear sector uses coordinate normals and the diagonal sector
uses face diagonals. The spatial estimate only needs the two odd
parities, so it survives every parity-preserving truncation.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction

open QFTInfra.LatticeMaximalCorrelation (Normal axisReflection diagonalReflection)

def StressParity (X : Observable) : Prop :=
  ∃ i j : Fin 3, i ≠ j ∧
    ((∀ σ, X (σ ∘ axisReflection i 0) = -X σ) ∧
     (∀ σ, X (σ ∘ axisReflection j 0) = -X σ) ∨
     (∀ σ, X (σ ∘ diagonalReflection i j 1 0) = -X σ) ∧
     (∀ σ, X (σ ∘ diagonalReflection i j (-1) 0) = -X σ))

variable {X Y : Observable}

theorem StressParity.of_admissible {c : Part} (h : Admissible c X) : StressParity X := by
  refine ⟨0, 1, by decide, ?_⟩
  cases c
  · exact .inr ⟨fun σ => h.diagonal_mirror σ 1 (.inl rfl),
      fun σ => h.diagonal_mirror σ (-1) (.inr rfl)⟩
  · exact .inl ⟨fun σ => h.shear_mirror σ 0 (.inl rfl),
      fun σ => h.shear_mirror σ 1 (.inr rfl)⟩

theorem PreservesParity.odd (h : PreservesParity X Y) (n : Normal)
    (hx : ∀ σ, X (σ ∘ n.mirror 0) = -X σ) :
    ∀ σ, Y (σ ∘ n.mirror 0) = -Y σ := by
  obtain ⟨π, s, he⟩ := mirror_signedPermutation n
  rw [he] at hx ⊢
  simpa only [neg_one_mul] using h π s (-1) (.inr rfl)
    (fun σ => by rw [hx, neg_one_mul])

theorem StressParity.preserve (h : StressParity X) (hXY : PreservesParity X Y) :
    StressParity Y := by
  obtain ⟨i, j, hij, h | h⟩ := h
  · refine ⟨i, j, hij, .inl ?_⟩
    rw [← Normal.axis_mirror, ← Normal.axis_mirror] at h ⊢
    exact ⟨hXY.odd _ h.1, hXY.odd _ h.2⟩
  · refine ⟨i, j, hij, .inr ?_⟩
    rw [← Normal.diag_mirror i j hij 1 (.inl rfl),
      ← Normal.diag_mirror i j hij (-1) (.inr rfl)] at h ⊢
    exact ⟨hXY.odd _ h.1, hXY.odd _ h.2⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end
