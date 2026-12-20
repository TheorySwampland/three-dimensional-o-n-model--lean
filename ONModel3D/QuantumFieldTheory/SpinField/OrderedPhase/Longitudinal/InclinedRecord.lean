module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.AxisReading
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.SelectedPrediction
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.ObservationSpan

/-! The conditional implication of longitudinal-zero/short.md, lines 30–48,
for a fixed real record function. The two unused axes are chosen inside
the proof; after that the comparison is on the original state. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase

open Filter MeasureTheory
open scoped Topology InnerProductSpace
open QFTModel.ONModel3D.StatisticalMechanics
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

namespace Longitudinal

open Critical.Charge (Residual)
open PolynomialField
open Sparse (weightedProduct)

variable {N : ℕ+} {β c d l : ℝ} {x y z : Fin N} {F : ℝ → ℝ}
  {ν : ProbabilityMeasure (SpinConfiguration N)}
  {W : (Spin N → ℝ) →ₗ[ℝ] SpinSpace (width N)}

theorem IsRecordResponse.uniform (hF : IsRecordResponse F) :
    ∃ η : ℝ, 0 < η ∧ ∀ t ∈ Set.Icc (-1 : ℝ) 1, F t ∈ Set.Icc η (1-η) := by
  have hn : (Set.Icc (-1:ℝ) 1).Nonempty := ⟨0,by norm_num⟩
  obtain ⟨a,ha,hlo⟩ := isCompact_Icc.exists_isMinOn hn hF.continuousOn
  obtain ⟨b,hb,hhi⟩ := isCompact_Icc.exists_isMaxOn hn hF.continuousOn
  refine ⟨min (F a) (1-F b),lt_min (hF.bounds a ha).1 (sub_pos.mpr (hF.bounds b hb).2),
    fun t ht => ⟨(min_le_left _ _).trans (hlo ht),?_⟩⟩
  exact (hhi ht).trans (le_sub_comm.mpr (min_le_right _ _))

theorem DegreeLE.weighted {P V : Spin N → ℝ} (hv : DegreeLE 1 V) (hp : DegreeLE 3 P)
    (l : ℝ) : DegreeLE 4 (weightedProduct P V l) :=
  hv.mul (hp.sub (DegreeLE.const l))

theorem inclined_comparison (hN : 5 ≤ N.val) (hβ : 0 < β) (hν : Face.IsMaximal β x ν)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (hcd : c^2 + d^2 = 1) (hd : 0 ≤ d)
    (hF : IsRecordResponse F) (l : ℝ) :
    ∀ t : ℝ, 0 < t → ∀ᶠ n in atTop, Sparse.CellComparison ν
      (F ∘ observedAxis x y c d) (otherAxis x y c d) (axisValue z) t l n := by
  obtain ⟨i,j,hij,hx,hy,hz⟩ := exists_two_unused_axes hN x y z
  let u : Residual i j := ⟨x,hx⟩
  let v : Residual i j := ⟨y,hy⟩
  let w : Residual i j := ⟨z,hz⟩
  intro t ht
  exact eventually_cellComparison_selected (u := u) (v := v) (z := w)
    hij (by omega) hβ hν (fun e => hxy (congrArg Subtype.val e))
    (fun e => hxz (congrArg Subtype.val e)) (fun e => hyz (congrArg Subtype.val e))
    hcd hd hF ht l

theorem inclined_wave_mem (hN : 5 ≤ N.val) (hβ : 0 < β) (hν : Face.IsMaximal β x ν)
    (hw : HasWave (encode N) ν W) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hcd : c^2 + d^2 = 1) (hd : 0 ≤ d) (hF : IsRecordResponse F)
    (hp : DegreeLE 3 (F ∘ observedAxis x y c d))
    (hA : axisMean ν (weightedProduct (F ∘ observedAxis x y c d) (otherAxis x y c d) l) = 0)
    (hB : axisMean ν (weightedProduct (F ∘ observedAxis x y c d) (axisValue z) l) = 0)
    (hz : W (weightedProduct (F ∘ observedAxis x y c d) (axisValue z) l) = 0) :
    W (weightedProduct (F ∘ observedAxis x y c d) (otherAxis x y c d) l) ∈
      Submodule.span ℝ {W (F ∘ observedAxis x y c d)} := by
  obtain ⟨η,hη,h⟩ := hF.uniform
  have hV := degree_otherAxis x y c d
  have hZ := degree_axisValue z
  have he := ergodic_of_pure hν.stationary (hν.pure (by omega) hβ)
  exact Sparse.wave_mem_of_comparison (by omega) hβ he hw (hp.mono (by decide))
    (hV.weighted hp l) (hZ.weighted hp l) hV.isPolynomial.continuous hZ.isPolynomial.continuous
    (abs_otherAxis_le hxy hcd) (abs_axisValue_le z) hη (fun s => h _ (observedAxis_mem hxy hcd s))
    hA hB hz (inclined_comparison hN hβ hν hxy hxz hyz hcd hd hF l)

end Longitudinal

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase
end
