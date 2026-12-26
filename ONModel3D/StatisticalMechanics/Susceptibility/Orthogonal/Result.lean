module

public import ONModel3D.StatisticalMechanics.Susceptibility.Orthogonal.Rotation
public import ONModel3D.StatisticalMechanics.Susceptibility.Orthogonal.Coordinate

/-! Normalization of the positive-field stiffness for an arbitrary stationary
field Gibbs state and an arbitrary orthogonal unit probe. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Orthogonal

open MeasureTheory
open scoped InnerProductSpace

theorem transfer {N : ℕ+} {i j : Fin N} {β h : ℝ}
    (hN : 2 ≤ N.val) (hij : i ≠ j) (hβ : 0 < β) (hh : 0 < h)
    (e u : Spin N) (heu : ⟪e.val, u.val⟫_ℝ = 0)
    (ν : ProbabilityMeasure (SpinConfiguration N)) (ht : IsTranslationInvariant ν)
    (hg : ExternalField.IsFieldGibbs β e h ν) :
    Summable (transverseMoment ν u) ∧ Moment.load β i j h / 6 ≤ fieldStiffness ν u h ∧
      fieldStiffness ν u h = Stiffness.Slab.fieldStiffness β i j h := by
  have hm := transverse_eq hN hij hβ hh e u heu ν ht hg
  obtain ⟨hs,he⟩ := euclidean hN hij hβ hh
  have hρ : fieldStiffness ν u h = Stiffness.Slab.fieldStiffness β i j h := by
    rw [fieldStiffness, hm, he, Stiffness.Slab.fieldStiffness]
    ring
  exact ⟨hm.symm ▸ hs, (load_le hN hij hβ hh).trans_eq hρ.symm, hρ⟩

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Orthogonal
end
