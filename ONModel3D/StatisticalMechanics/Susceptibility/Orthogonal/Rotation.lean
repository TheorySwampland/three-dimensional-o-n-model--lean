module

public import ONModel3D.StatisticalMechanics.Susceptibility.Moment.Definition
import ONModel3D.StatisticalMechanics.FixedCenter.Large.Charge.Rotate

/-! Transfer the transverse coordinate kernel to an arbitrary orthogonal
pair of spin directions in a stationary positive-field Gibbs state. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Orthogonal

open MeasureTheory PhaseDiagram
open Stiffness.Slab (fieldKernel)
open ExternalField (unit selectedState selectedState_spec integral_pair_rotate rotatePoint_symm)
open scoped InnerProductSpace

variable {N : ℕ+} {i j : Fin N} {β h : ℝ}

theorem coordinate (j : Fin N) (s : Spin N) : ⟪(unit j).val, s.val⟫_ℝ = s.val j := by
  simp [unit, EuclideanSpace.inner_single_left]

theorem frame (hij : i ≠ j) (e u : Spin N) (heu : ⟪e.val, u.val⟫_ℝ = 0) :
    ∃ U : SpinSpace N ≃ₗᵢ[ℝ] SpinSpace N, rotatePoint U (unit i) = e ∧ rotatePoint U (unit j) = u := by
  have horth : ⟪(unit i).val, (unit j).val⟫_ℝ = ⟪e.val, u.val⟫_ℝ := by
    rw [heu, coordinate]
    simp [unit, hij]
  obtain ⟨U,h₁,h₂⟩ := FixedCenter.Large.Charge.exists_isometry
    ((norm_eq_of_mem_sphere (unit i)).trans (norm_eq_of_mem_sphere e).symm)
    ((norm_eq_of_mem_sphere (unit j)).trans (norm_eq_of_mem_sphere u).symm) horth
  exact ⟨U, Subtype.ext h₁, Subtype.ext h₂⟩

theorem pair (hN : 2 ≤ N.val) (hij : i ≠ j) (hβ : 0 < β) (hh : 0 < h)
    (e u : Spin N) (heu : ⟪e.val, u.val⟫_ℝ = 0)
    (ν : ProbabilityMeasure (SpinConfiguration N)) (ht : IsTranslationInvariant ν)
    (hg : ExternalField.IsFieldGibbs β e h ν) (x : Site) :
    (∫ σ, ⟪u.val, (σ 0).val⟫_ℝ * ⟪u.val, (σ x).val⟫_ℝ ∂ν.toMeasure) = fieldKernel β i j h x := by
  obtain ⟨U,he,hu⟩ := frame hij e u heu
  have hs := (selectedState_spec hN hβ (unit i) hh).rotate U
  rw [he] at hs
  rw [hs.unique ν ht hg, integral_pair_rotate, ← hu, rotatePoint_symm]
  simp only [coordinate, fieldKernel]

theorem transverse_eq (hN : 2 ≤ N.val) (hij : i ≠ j) (hβ : 0 < β) (hh : 0 < h)
    (e u : Spin N) (heu : ⟪e.val, u.val⟫_ℝ = 0)
    (ν : ProbabilityMeasure (SpinConfiguration N)) (ht : IsTranslationInvariant ν)
    (hg : ExternalField.IsFieldGibbs β e h ν) :
    transverseMoment ν u = fun x : Site => (∑ k, (x k : ℝ)^2) * fieldKernel β i j h x := by
  funext x
  rw [transverseMoment, pair hN hij hβ hh e u heu ν ht hg]

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Orthogonal
end
