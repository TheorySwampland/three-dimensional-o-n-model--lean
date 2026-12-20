module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.CubicObservation
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.OddRecordMap
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.OddExpansion

/-! The degree-specific implication in longitudinal-zero/short.md (4).
Only the base and a single perturbation of the selected degree are used.
Taking the odd part is done on the functions before evaluating their waves. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase

open Filter MeasureTheory
open scoped Topology InnerProductSpace
open QFTModel.ONModel3D.StatisticalMechanics
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

namespace Longitudinal

open PolynomialField

variable {N : ℕ+} {β c d : ℝ} {x y z : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {W : (Spin N → ℝ) →ₗ[ℝ] SpinSpace (width N)}

private theorem base_mem {U Z : Spin N → ℝ} {M : Submodule ℝ (SpinSpace (width N))}
    (h : W (Z*U) ∈ M) (hz : W Z ∈ M) : W (axisCubic Z U base) ∈ M := by
  have he : axisCubic Z U base = ((1/2:ℝ) • Z) + ((1/4:ℝ) • (Z*U)) := by
    rw [axisCubic_apply,cubicReading_base]
    ext s
    simp only [Pi.mul_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  rw [he,map_add,map_smul,map_smul]
  exact M.add_mem (M.smul_mem _ hz) (M.smul_mem _ h)

theorem HasWave.odd_observation (hw : HasWave (encode N) ν W)
    (hν : Face.IsMaximal β x ν) (hN : 5 ≤ N.val) (hβ : 0 < β)
    (hm : 0 < spontaneousMagnetization N β) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hcd : c^2 + d^2 = 1) (hd : 0 < d) (k : Fin 4)
    (hz : W (axisValue z * observedAxis x y c d) ∈ Submodule.span ℝ {W (axisValue z)})
    (hk : W (axisValue z * observedAxis x y c d ^ k.val) ∈
      Submodule.span ℝ {W (axisValue z)})
    (ho : W (oddPart y (observedAxis x y c d ^ k.val)) ∈ Submodule.span ℝ {W (axisValue y)}) :
    W (oddPart y (otherAxis x y c d * observedAxis x y c d ^ k.val)) ∈
      Submodule.span ℝ {W (axisValue y)} := by
  let M := Submodule.span ℝ {W (axisValue z)}
  have hmz : W (axisValue z) ∈ M := Submodule.subset_span (Set.mem_singleton _)
  have hb : W (axisCubic (axisValue z) (observedAxis x y c d) base) ∈ M := base_mem hz hmz
  have hmy : W (axisValue y) ∈ Submodule.span ℝ {W (axisValue y)} :=
    Submodule.subset_span (Set.mem_singleton _)
  refine hw.odd_companion_mem hν (by omega) hβ hxy (degree_observedAxis x y c d)
    (degree_otherAxis x y c d) k _ ?_ ?_ ho ?_ ?_
  · rw [odd_observed_one hxy,map_smul]
    exact Submodule.smul_mem _ _ hmy
  · rw [odd_companion hxy,map_smul]
    exact Submodule.smul_mem _ _ hmy
  · exact hw.cubic_observation hν hN hβ hm hxy hxz hyz hcd hd isRecordResponse_base hb
  · refine Eventually.of_forall fun t hrec => ?_
    have ht : W (axisCubic (axisValue z) (observedAxis x y c d)
        (base + t • Pi.single k 1)) ∈ M := by
      rw [map_add,map_smul,axisCubic_single,map_add,map_smul]
      exact M.add_mem hb (M.smul_mem t hk)
    exact hw.cubic_observation hν hN hβ hm hxy hxz hyz hcd hd hrec ht

end Longitudinal

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase
end
