module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.AxisZero
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.VectorLimit

/-! Transverse limit in the ordered phase for N ≥ 5.
The longitudinal exclusion uses the three inclinations of longitudinal-zero/short.md
and the rank argument in proof.md, sections (5)–(9). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase

open Filter MeasureTheory QFTInfra.Foundation
open scoped Topology InnerProductSpace
open QFTModel.ONModel3D.StatisticalMechanics
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

theorem longitudinalZero_of_five_le {N : ℕ+} {β m : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
    {e : Spin N} (hN : 5 ≤ N.val) (hβ : 0 < β) (he : IsErgodicGibbsState β ν)
    (hm : 0 < m) (hmag : magnetization ν = m • e.val) :
    LongitudinalZero ν e := by
  apply Longitudinal.longitudinalZero_of_maximal_axis hN hβ he hm hmag
  intro x μ W hμ hp hw
  obtain ⟨y,hy,_,_⟩ := Longitudinal.exists_unused_axis (by omega) x x x
  exact hw.longitudinal_zero hμ hN hβ hp hy.symm

theorem goldstone_limit_of_five_le (N : ℕ+) (hN : 5 ≤ N.val) (β : ℝ) (hβ : 0 < β)
    (ν : ProbabilityMeasure (SpinConfiguration N)) (hν : IsErgodicGibbsState β ν)
    (m : ℝ) (hm : 0 < m) (e : Spin N) (hmag : magnetization ν = m • e.val) :
    ∃ (α : ℝ) (μ : FieldLaw N) (F : Scale → SpinConfiguration N → Field N),
      0 < α ∧ m ^ 2 ≤ β * α ∧ β * α ≤ 1 ∧
      (∀ R, IsFluctuation (m • e.val) R (F R)) ∧
      HasFieldLimit atTop (fun R => ν.map (F R)) μ ∧ IsTransverseFreeField e α μ :=
  (goldstone_iff_longitudinal_of_four_le (by omega) hβ hν hm hmag).mpr
    (longitudinalZero_of_five_le hN hβ hν hm hmag)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase
end
