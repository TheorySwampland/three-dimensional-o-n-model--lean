module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Hidden.PositiveMirror
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Length.FixReflection
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Length.MoveAxis
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Length.AverageIntegral

/-! Invariance of the single-site marginal at positive magnetization,
embedding/charge-axis.md, lines 22 and 59. Factor each stabilizer
element into reflections which preserve the magnetization. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

open Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace Hidden

open QuantumFieldTheory.SpinField.Critical.Amplitude (axis)
open Length (pole)

variable {N : ℕ+} {i j : Fin N} {β m : ℝ} {μ : ProbabilityMeasure (SpinConfiguration N)}

theorem preserves_transverse (hij : i ≠ j) (hN : 3 ≤ N.val) (hβ : 0 < β)
    (he : IsErgodicGibbsState β μ) (hm : 0 < m) (hmag : magnetization μ = m • pole i)
    {u : Spin N} (hu : ⟪u.val,pole i⟫_ℝ = 0) : PreservesOrigin μ (Sign.mirror u) := by
  have horth : ⟪(axis i).val,u.val⟫_ℝ = 0 := (real_inner_comm ..).trans hu
  obtain ⟨V,hV,hW⟩ := Length.exists_align_plane hij (axis i) u horth
  have hi : magnetization (rotateLaw V μ) = m • pole i := by
    change V (pole i) = pole i at hV
    rw [magnetization_rotate,hmag,map_smul,hV]
  have h₁ : 0 < magnetization (rotateLaw V μ) i := by
    simpa only [hi,PiLp.smul_apply,smul_eq_mul,Length.pole_apply,ite_true,mul_one] using hm
  have h₂ : magnetization (rotateLaw V μ) j = 0 := by
    simp [hi,Length.pole_apply,hij.symm]
  exact (preserves_axis hij hN hβ (ergodic_rotate V he) h₁ h₂).transfer (Length.mirror_transport hW)

theorem preserves_stabilizer (hij : i ≠ j) (hN : 3 ≤ N.val) (hβ : 0 < β)
    (he : IsErgodicGibbsState β μ) (hm : 0 < m) (hmag : magnetization μ = m • pole i)
    (U : SpinSpace N ≃ₗᵢ[ℝ] SpinSpace N) (hu : U (pole i) = pole i) :
    PreservesOrigin μ U := by
  obtain ⟨l,hl,hlU⟩ := Length.reflections_fix_generate U hu
  rw [← hlU]
  clear hu hlU
  induction l with
  | nil => exact preservesOrigin_one μ
  | cons u l ih =>
    rw [List.map_cons,List.prod_cons]
    exact (preserves_transverse hij hN hβ he hm hmag (hl u List.mem_cons_self)).mul
      (ih (fun v hv => hl v (List.mem_cons_of_mem _ hv)))

theorem integral_fixedAverage (hij : i ≠ j) (hN : 3 ≤ N.val) (hβ : 0 < β)
    (he : IsErgodicGibbsState β μ) (hm : 0 < m) (hmag : magnetization μ = m • pole i)
    {F : SpinSpace N → ℝ} (hf : Continuous F) :
    (∫ σ, Length.fixedAverage i F (σ 0).val ∂μ.toMeasure) =
      ∫ σ, F (σ 0).val ∂μ.toMeasure := by
  rw [Length.integral_fixedAverage_origin i μ hf]
  have hconst (g : ↥(Length.fixGroup i)) :
      (∫ σ, F (spinAction g.val (σ 0).val) ∂μ.toMeasure) =
        ∫ σ, F (σ 0).val ∂μ.toMeasure :=
    (preserves_stabilizer hij hN hβ he hm hmag _ (Length.spinAction_fix g)
      ⟨_,hf.comp continuous_subtypeVal⟩).symm
  simp only [hconst,integral_const,probReal_univ,one_smul]

end Hidden

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
end
