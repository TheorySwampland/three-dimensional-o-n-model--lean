module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Hidden.PowerOrder
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Hidden.Alignment
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Hidden.OneSite

/-! The origin marginal under reflection of a transverse coordinate,
embedding/charge-axis.md, line 22. Charged real parts agree with the
aligned state. Maximality of their moduli then kills the imaginary parts. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

open Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace Hidden

open QuantumFieldTheory.SpinField.Critical
open Activation (Record pr continuous_pr)
open Amplitude (axis)

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {μ : ProbabilityMeasure (SpinConfiguration N)}

theorem projected_im_zero (hij : i ≠ j) (hN : 3 ≤ N.val) (hβ : 0 < β)
    (he : IsErgodicGibbsState β μ) (hi : 0 < magnetization μ i) (hj : magnetization μ j = 0)
    (l : ℕ) (H : C(Record i j,ℝ)) :
    (∫ σ, H (pr i j σ) * ((sample i j σ)^l).im ∂μ.toMeasure) = 0 := by
  obtain ⟨ν,h⟩ := exists_aligned hij he.2.1 he.1
  have hz (K : C(Record i j,ℝ)) (hk : ∀ U, 0 ≤ K U) :=
    h.power_im_zero hβ.le l K hk (h.projected_power hN hβ he hi hj l K)
  let W : C(Record i j,ℝ) := ContinuousMap.const _ ‖H‖
  have h₁ : ∀ U, 0 ≤ (H+W) U := by
    intro U
    have hle := H.norm_coe_le_norm U
    rw [Real.norm_eq_abs] at hle
    change 0 ≤ H U + ‖H‖
    linarith only [(abs_le.mp hle).1]
  have ht (K : C(Record i j,ℝ)) :
      Integrable (fun σ => K (pr i j σ) * ((sample i j σ)^l).im) μ.toMeasure :=
    ((K.continuous.comp (continuous_pr i j)).mul
      (Complex.continuous_im.comp ((continuous_sample i j).pow l))).integrable_of_hasCompactSupport
        (.of_compactSpace _)
  have hp := hz (H+W) h₁
  simp only [ContinuousMap.add_apply,add_mul] at hp
  rwa [integral_add (ht H) (ht W),hz W (fun _ => norm_nonneg H),add_zero] at hp

def PreservesOrigin (μ : ProbabilityMeasure (SpinConfiguration N))
    (U : SpinSpace N ≃ₗᵢ[ℝ] SpinSpace N) : Prop :=
  ∀ F : C(Spin N,ℝ), (∫ σ, F (σ 0) ∂μ.toMeasure) =
    ∫ σ, F (rotateSpin U (σ 0)) ∂μ.toMeasure

theorem preserves_axis (hij : i ≠ j) (hN : 3 ≤ N.val) (hβ : 0 < β)
    (he : IsErgodicGibbsState β μ) (hi : 0 < magnetization μ i) (hj : magnetization μ j = 0) :
    PreservesOrigin μ (Sign.mirror (axis j)) :=
  integral_oneSite_mirror hij (projected_im_zero hij hN hβ he hi hj)

theorem PreservesOrigin.mul {U V : SpinSpace N ≃ₗᵢ[ℝ] SpinSpace N}
    (hu : PreservesOrigin μ U) (hv : PreservesOrigin μ V) :
    PreservesOrigin μ (U * V) := by
  intro F
  exact (hu F).trans (hv (F.comp ⟨_,(rotateSpin U).continuous⟩))

theorem preservesOrigin_one (μ : ProbabilityMeasure (SpinConfiguration N)) :
    PreservesOrigin μ 1 := by
  intro F
  rfl

theorem PreservesOrigin.transfer {U V W : SpinSpace N ≃ₗᵢ[ℝ] SpinSpace N}
    (h : PreservesOrigin (rotateLaw V μ) W)
    (he : ∀ s, rotateSpin W (rotateSpin V s) = rotateSpin V (rotateSpin U s)) :
    PreservesOrigin μ U := by
  intro F
  let G : C(Spin N,ℝ) := F.comp ⟨_,(rotateSpin V).symm.continuous⟩
  have hi (f : Spin N → ℝ) (hf : Continuous f) :
      (∫ σ, f (σ 0) ∂(rotateLaw V μ).toMeasure) =
        ∫ σ, f (rotateSpin V (σ 0)) ∂μ.toMeasure := by
    have hc : Continuous (fun σ : SpinConfiguration N => f (σ 0)) :=
      hf.comp (continuous_apply _)
    rw [rotateLaw,ProbabilityMeasure.toMeasure_map,
      integral_map (rotateConfig V).measurable.aemeasurable hc.aestronglyMeasurable]
    rfl
  have hg := h G
  rw [hi _ G.continuous,hi (fun s => G (rotateSpin W s))
    (G.continuous.comp (rotateSpin W).continuous)] at hg
  have hG (s : Spin N) : G (rotateSpin V s) = F s :=
    congrArg F ((rotateSpin V).symm_apply_apply s)
  simpa only [he,hG] using hg

end Hidden

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
end
