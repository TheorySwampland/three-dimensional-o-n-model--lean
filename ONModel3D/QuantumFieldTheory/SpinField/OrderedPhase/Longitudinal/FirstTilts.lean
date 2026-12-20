module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.OddStep
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.TransverseExpansion
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.TraceWave
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.Angle

/-! Successive recovery of the first two mixed transverse readings. At the
second tilt the coefficient of the unknown square is zero before invoking
the observation theorem. See longitudinal-zero/short.md, lines 50–69. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase

open Filter MeasureTheory
open scoped Topology InnerProductSpace
open QFTModel.ONModel3D.StatisticalMechanics
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

namespace Longitudinal

open PolynomialField

variable {N : ℕ+} {β : ℝ} {x y z : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {W : (Spin N → ℝ) →ₗ[ℝ] SpinSpace (width N)}

theorem HasWave.first_transverse (hw : HasWave (encode N) ν W)
    (hν : Face.IsMaximal β x ν) (hN : 5 ≤ N.val) (hβ : 0 < β)
    (hm : 0 < spontaneousMagnetization N β) (hxy : x ≠ y) :
    W (axisValue x * axisValue y) ∈ Submodule.span ℝ {W (axisValue y)} := by
  obtain ⟨z,hzx,hzy,_⟩ := exists_unused_axis (by omega) x y x
  have h4 : 4 ≤ N.val := by omega
  have hz : W (axisValue z * observedAxis x y 0 1) ∈ Submodule.span ℝ {W (axisValue z)} := by
    rw [hw.transverse_one hν h4 hβ hxy hzx.symm hzy.symm,zero_smul]
    exact Submodule.zero_mem _
  have hk : W (oddPart y (observedAxis x y 0 1)) ∈ Submodule.span ℝ {W (axisValue y)} := by
    rw [odd_observed_one hxy,one_smul]
    exact Submodule.subset_span (Set.mem_singleton _)
  have ho := hw.odd_observation hν hN hβ hm hxy hzx.symm hzy.symm
    (c := 0) (d := 1) (by norm_num) zero_lt_one 1 hz
    (by simpa using hz) (by simpa using hk)
  change W (oddPart y (otherAxis x y 0 1 * observedAxis x y 0 1 ^ 1)) ∈ _ at ho
  rw [pow_one,odd_companion_one hxy] at ho
  simpa using ho

theorem HasWave.second_transverse (hw : HasWave (encode N) ν W)
    (hν : Face.IsMaximal β x ν) (hN : 5 ≤ N.val) (hβ : 0 < β)
    (hm : 0 < spontaneousMagnetization N β) (hxy : x ≠ y) :
    W (axisValue x ^ 2 * axisValue y) ∈ Submodule.span ℝ {W (axisValue y)} := by
  obtain ⟨z,hzx,hzy,_⟩ := exists_unused_axis (by omega) x y x
  have h4 : 4 ≤ N.val := by omega
  let M := Submodule.span ℝ {W (axisValue y)}
  let L := Submodule.span ℝ {W (axisValue z)}
  have hy : W (axisValue y) ∈ M := Submodule.subset_span (Set.mem_singleton _)
  have hz : W (axisValue z) ∈ L := Submodule.subset_span (Set.mem_singleton _)
  obtain ⟨c,d,hc,_,hd,_,hu,ht,_⟩ := exists_angle_two (Nat.cast_nonneg (α := ℝ) N.val)
  have h₁ : W (axisValue z * observedAxis x y c d) ∈ L := by
    rw [hw.transverse_one hν h4 hβ hxy hzx.symm hzy.symm]
    exact L.smul_mem _ (hw.first_transverse hν hN hβ hm hzx.symm)
  have h₂ : W (axisValue z * observedAxis x y c d ^ 2) ∈ L := by
    have htr := hw.mixed_trace hν h4 hβ hxy hzx.symm hzy.symm 0 (by decide)
    simp only [pow_zero,one_mul,Nat.zero_add] at htr
    rw [hw.transverse_two hν h4 hβ hxy hzx.symm hzy.symm,angle_two_Z ht htr]
    exact L.smul_mem _ hz
  have he : W (oddPart y (observedAxis x y c d ^ 2)) ∈ M := by
    rw [odd_observed_two hxy,map_smul]
    exact M.smul_mem _ (hw.first_transverse hν hN hβ hm hxy)
  have ho := hw.odd_observation hν hN hβ hm hxy hzx.symm hzy.symm hu hd 2 h₁ h₂ he
  change W (oddPart y (otherAxis x y c d * observedAxis x y c d ^ 2)) ∈ M at ho
  rw [odd_companion_two hxy,map_sub,map_smul,map_smul] at ho
  have htr := hw.cube_trace hν h4 hβ hxy 0 (by decide)
  simp only [pow_zero,one_mul,Nat.zero_add] at htr
  exact mem_of_angle_two_odd hc hu ht htr hy ho

end Longitudinal

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase
end
