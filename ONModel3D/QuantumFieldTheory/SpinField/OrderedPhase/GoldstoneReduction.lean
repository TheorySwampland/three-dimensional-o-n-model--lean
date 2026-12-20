module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Reduction
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.AmplitudeUpper
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated

/-! For positive magnetization it suffices to identify every limiting
field as a transverse free field with a common coefficient. The two
amplitude inequalities follow from the lattice estimates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase

open Filter MeasureTheory QFTInfra.Foundation
open scoped Topology InnerProductSpace
open QFTModel.ONModel3D.StatisticalMechanics
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

theorem goldstone_limit_iff_transverse (N : ℕ+) (β : ℝ) (hβ : 0 < β)
    (ν : ProbabilityMeasure (SpinConfiguration N)) (hν : IsErgodicGibbsState β ν)
    (m : ℝ) (hm : 0 < m) (e : Spin N) (hmag : magnetization ν = m • e.val) :
    (∃ (α : ℝ) (μ : FieldLaw N) (F : Scale → SpinConfiguration N → Field N),
      0 < α ∧ m ^ 2 ≤ β * α ∧ β * α ≤ 1 ∧
      (∀ R, IsFluctuation (m • e.val) R (F R)) ∧
      HasFieldLimit atTop (fun R => ν.map (F R)) μ ∧ IsTransverseFreeField e α μ) ↔
    ∃ α : ℝ, ∀ R : ℕ → Scale, Tendsto R atTop atTop → ∀ μ : FieldLaw N,
      HasFieldLimit atTop (fun n => ν.map (fluctuation (m • e.val) (R n))) μ →
        IsTransverseFreeField e α μ := by
  rw [goldstone_limit_iff_subseq hν hβ hmag]
  constructor
  · rintro ⟨α,_,_,_,h⟩
    exact ⟨α,h⟩
  rintro ⟨α,h⟩
  by_cases hn : N = 1
  · subst N
    obtain ⟨hp,hl,hu⟩ := amplitude_one_div hβ hm e hmag
    refine ⟨1 / β,hp,hl,hu,?_⟩
    intro R hR μ hμ
    exact (transverseFreeField_one_iff e _ μ).mpr
      ((transverseFreeField_one_iff e α μ).mp (h R hR μ hμ))
  have hn' : 2 ≤ N.val := by
    have hn1 : N.val ≠ 1 := fun h => hn (Subtype.ext h)
    exact Nat.succ_le_of_lt (lt_of_le_of_ne (show 1 ≤ N.val from N.property) hn1.symm)
  obtain ⟨R,hR⟩ := exists_seq_tendsto (atTop : Filter Scale)
  obtain ⟨k,μ,hk,hμ⟩ := exists_fluctuation_limit_subseq hν hβ hmag hR
  have hl := hR.comp hk.tendsto_atTop
  obtain ⟨hp,hlo,hhi⟩ := amplitude_interval hn' hν.2.1 hν.1 hβ hm hmag hl hμ
    (h (R ∘ k) hl μ hμ)
  exact ⟨α,hp,hlo,hhi,h⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase
end
