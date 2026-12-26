module

public import ONModel3D.StatisticalMechanics.Cylinder.Vacuum.Fixed

/-! All vacuum waves are internal singlets, including the distinguished
strictly positive representative. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Vacuum

open MeasureTheory
open FixedCenter.Large
open scoped InnerProductSpace ComplexConjugate

variable {N L : ℕ+} {β r : ℝ}

theorem invariant_of_eigen (h : IsVacuumValue N L β r) {f : Wave N L}
    (he : IsEigenfunction β r f) (g : GroupO N) (s t : Layer N L)
    (hr : Rotates g s t) : f t = f s := by
  rw [← turn_eq hr]
  exact DFunLike.congr_fun (fixed _ (turn_preserving L g) (kernel_turn β g) h he) s

theorem positive_invariant (h : IsVacuumValue N L β r) :
    ∃ f : Wave N L, (∀ s, 0 < (f s).re ∧ (f s).im = 0) ∧
      (∀ g s t, Rotates g s t → f t = f s) ∧ IsEigenfunction β r f := by
  obtain ⟨f,hp,he⟩ := positive h
  exact ⟨f,hp,invariant_of_eigen h he,he⟩

theorem invariant (h : IsVacuumValue N L β r) :
    ∃ f : Wave N L, f ≠ 0 ∧ (∀ g s t, Rotates g s t → f t = f s) ∧ IsEigenfunction β r f := by
  obtain ⟨f,hp,hi,he⟩ := positive_invariant h
  exact ⟨f,wave_ne_zero hp,hi,he⟩

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Vacuum
end
