module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.FirstTilts

/-! The third tilt of longitudinal-zero/short.md, lines 70–83. Its odd
part involves the two previously recovered vectors and one new vector.
The resulting degree-three span is independent of the tilt. -/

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

theorem HasWave.third_transverse (hw : HasWave (encode N) ν W)
    (hν : Face.IsMaximal β x ν) (hN : 5 ≤ N.val) (hβ : 0 < β)
    (hm : 0 < spontaneousMagnetization N β) (hxy : x ≠ y) :
    W (axisValue x ^ 3 * axisValue y) ∈ Submodule.span ℝ {W (axisValue y)} := by
  obtain ⟨z,hzx,hzy,_⟩ := exists_unused_axis (by omega) x y x
  have h4 : 4 ≤ N.val := by omega
  let M := Submodule.span ℝ {W (axisValue y)}
  let L := Submodule.span ℝ {W (axisValue z)}
  have hy : W (axisValue y) ∈ M := Submodule.subset_span (Set.mem_singleton _)
  have hxy₂ : W (axisValue x ^ 2 * axisValue y) ∈ M :=
    hw.second_transverse hν hN hβ hm hxy
  have hxz₁ := hw.first_transverse hν hN hβ hm hzx.symm
  obtain ⟨c,d,hc,_,hd,_,hu,ht,_⟩ := exists_angle_three (Nat.cast_nonneg (α := ℝ) N.val)
  have h₁ : W (axisValue z * observedAxis x y c d) ∈ L := by
    rw [hw.transverse_one hν h4 hβ hxy hzx.symm hzy.symm]
    exact L.smul_mem _ hxz₁
  have h₃ : W (axisValue z * observedAxis x y c d ^ 3) ∈ L := by
    have htr := hw.mixed_trace hν h4 hβ hxy hzx.symm hzy.symm 1 le_rfl
    simp only [pow_one,show (1:ℕ)+2 = 3 from rfl] at htr
    rw [hw.transverse_three hν h4 hβ hxy hzx.symm hzy.symm,angle_three_Z ht htr]
    exact L.smul_mem _ hxz₁
  have he : W (oddPart y (observedAxis x y c d ^ 3)) ∈ M := by
    have htr := hw.cube_trace hν h4 hβ hxy 0 (by decide)
    simp only [pow_zero,one_mul,Nat.zero_add] at htr
    rw [odd_observed_three hxy,map_add,map_smul,map_smul,htr]
    exact M.add_mem (M.smul_mem _ hxy₂) (M.smul_mem _ (M.smul_mem _ (M.sub_mem hy hxy₂)))
  have ho := hw.odd_observation hν hN hβ hm hxy hzx.symm hzy.symm hu hd 3 h₁ h₃ he
  change W (oddPart y (otherAxis x y c d * observedAxis x y c d ^ 3)) ∈ M at ho
  rw [odd_companion_three hxy,map_add,map_smul,map_smul] at ho
  have htr := hw.cube_trace hν h4 hβ hxy 1 le_rfl
  simp only [pow_one,show (1:ℕ)+2 = 3 from rfl] at htr
  exact mem_of_angle_three_odd hc hu ht htr (hw.first_transverse hν hN hβ hm hxy) ho

theorem HasWave.transverse_span (hw : HasWave (encode N) ν W)
    (hν : Face.IsMaximal β x ν) (hN : 5 ≤ N.val) (hβ : 0 < β)
    (hm : 0 < spontaneousMagnetization N β) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (c d : ℝ) (k : Fin 4) :
    W (axisValue z * observedAxis x y c d ^ k.val) ∈ Submodule.span ℝ {W (axisValue z)} := by
  have h4 : 4 ≤ N.val := by omega
  let M := Submodule.span ℝ {W (axisValue z)}
  have hz : W (axisValue z) ∈ M := Submodule.subset_span (Set.mem_singleton _)
  have h₁ := hw.first_transverse hν hN hβ hm hxz
  have h₂ := hw.second_transverse hν hN hβ hm hxz
  have h₃ := hw.third_transverse hν hN hβ hm hxz
  fin_cases k
  · change W (axisValue z * _ ^ (0:ℕ)) ∈ M
    rw [pow_zero,mul_one]
    exact hz
  · change W (axisValue z * _ ^ (1:ℕ)) ∈ M
    rw [pow_one,hw.transverse_one hν h4 hβ hxy hxz hyz]
    exact M.smul_mem _ h₁
  · have htr := hw.mixed_trace hν h4 hβ hxy hxz hyz 0 (by decide)
    simp only [pow_zero,one_mul,Nat.zero_add] at htr
    change W (axisValue z * _ ^ (2:ℕ)) ∈ M
    rw [hw.transverse_two hν h4 hβ hxy hxz hyz,htr]
    exact M.add_mem (M.smul_mem _ h₂) (M.smul_mem _ (M.smul_mem _ (M.sub_mem hz h₂)))
  · have htr := hw.mixed_trace hν h4 hβ hxy hxz hyz 1 le_rfl
    simp only [pow_one,show (1:ℕ)+2 = 3 from rfl] at htr
    change W (axisValue z * _ ^ (3:ℕ)) ∈ M
    rw [hw.transverse_three hν h4 hβ hxy hxz hyz,htr]
    exact M.add_mem (M.smul_mem _ h₃) (M.smul_mem _ (M.smul_mem _ (M.sub_mem h₁ h₃)))

theorem HasWave.axisCubic_span (hw : HasWave (encode N) ν W)
    (hν : Face.IsMaximal β x ν) (hN : 5 ≤ N.val) (hβ : 0 < β)
    (hm : 0 < spontaneousMagnetization N β) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (c d : ℝ) (a : Fin 4 → ℝ) :
    W (axisValue z * cubicReading (observedAxis x y c d) a) ∈
      Submodule.span ℝ {W (axisValue z)} := by
  rw [← axisCubic_apply,axisCubic_sum,map_sum]
  refine Submodule.sum_mem _ fun k _ => ?_
  rw [map_smul]
  exact Submodule.smul_mem _ _ (hw.transverse_span hν hN hβ hm hxy hxz hyz c d k)

end Longitudinal

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase
end
