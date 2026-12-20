module

public import ONModel3D.StatisticalMechanics.FixedCenter.Mirror
public import ONModel3D.StatisticalMechanics.FixedCenter.Determination
import Mathlib.Tactic.Ring

/-! Subtracting the two extreme tests recovers the mixed real moment in
center-plane/twoblock.md, lines 34–41. Separate conjugations of the blocks
then recover each complex moment. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter

open MeasureTheory PhaseDiagram
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Radial (Split)

variable {N : ℕ+} {A : Finset (Fin N)} {i j : Fin N} {D : Split A i j}
    {μ ν : ProbabilityMeasure (SpinConfiguration N)}

theorem Mirrors.eq_of_test (h : Mirrors D) (hm : IsIsotropic μ) (hn : IsIsotropic ν)
    (he : ∀ t ∈ Set.Icc (-1 : ℝ) 1, ∀ p q : Letters Site,
      (∫ σ, test D t p q σ ∂μ.toMeasure) = ∫ σ, test D t p q σ ∂ν.toMeasure) : μ = ν := by
  apply eq_of_joint D
  intro p q
  have hd (σ : SpinConfiguration N) :
      (FixedCenter.first D p σ).re * (FixedCenter.second D q σ).re =
        (test D 1 p q σ - test D (-1) p q σ) / 2 := by
    rw [test_eq, test_eq, contrast, contrast]
    ring
  have hi (ρ : ProbabilityMeasure (SpinConfiguration N)) (t : ℝ) :
      Integrable (test D t p q) ρ.toMeasure :=
    (continuous_test D t p q).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hle : (-1 : ℝ) ≤ 1 := (neg_nonpos.mpr zero_le_one).trans zero_le_one
  rw [h.integral_joint hm, h.integral_joint hn]
  simp_rw [hd]
  rw [integral_div, integral_div, integral_sub (hi μ 1) (hi μ (-1)),
    integral_sub (hi ν 1) (hi ν (-1)), he 1 (Set.right_mem_Icc.mpr hle),
    he (-1) (Set.left_mem_Icc.mpr hle)]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter
end
