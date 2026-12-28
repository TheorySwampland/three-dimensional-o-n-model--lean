module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Compact.Sample
public import Mathlib.Tactic.FieldSimp

/-! # A uniform number of samples for an absolute error tolerance -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Compact

open MeasureTheory Filter

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace X] [CompactSpace Y] [MeasurableSpace X] [MeasurableSpace Y]
    [BorelSpace X] [BorelSpace Y] {μ : Measure X} {ν : Measure Y} {c : ℝ}

theorem size {ε : ℝ} (hε : 0 < ε) (c : ℝ) :
    ∃ n : ℕ, 0 < (n:ℝ) ∧ c^2 ≤ n * ε^2 := by
  obtain ⟨n,hn⟩ := exists_nat_gt (c^2 / ε^2)
  exact ⟨n,lt_of_le_of_lt (by positivity) hn,(div_le_iff₀ (by positivity : 0 < ε^2)).mp hn.le⟩

theorem small_error [IsProbabilityMeasure μ] {d : X → ℝ} (hd : Continuous d)
    {ε : ℝ} (hε : 0 < ε) (hi : (∫ x, d x ^ 2 ∂μ) ≤ ε^2) :
    (∫ x, |d x| ∂μ) ≤ ε := by
  have hu (x) : 2*ε * |d x| ≤ d x ^ 2 + ε^2 := by
    have h := sq_nonneg (|d x|-ε)
    rw [sub_sq,sq_abs] at h
    linarith only [h]
  have hl := compact_integrable (μ := μ) hd.abs
  have hr : Integrable (fun x => d x ^ 2) μ := compact_integrable (hd.pow 2)
  have he := integral_mono (hl.const_mul (2*ε)) (hr.add (integrable_const (ε^2))) hu
  rw [integral_const_mul,integral_add' hr (integrable_const _),integral_const,
    probReal_univ,one_smul] at he
  apply le_of_mul_le_mul_left _ hε
  linarith only [he,hi]

variable [T2Space X] [SecondCountableTopology X] [SecondCountableTopology Y]
    {f : X × Y → ℝ} {n : ℕ} {ε : ℝ}

theorem empirical (μ : Measure X) [IsProbabilityMeasure μ]
    (ν : Measure Y) [IsProbabilityMeasure ν] (hf : Continuous f) (hb : ∀ q, |f q| ≤ c)
    (hε : 0 < ε) (hn : 0 < (n:ℝ)) (hv : c^2 ≤ n * ε^2) :
    ∃ u : Fin n → Y,
      (∫ x, |(∫ y, f (x,y) ∂ν) - (n:ℝ)⁻¹ * ∑ i, f (x,u i)| ∂μ) ≤ ε := by
  obtain ⟨u,hu⟩ := samples μ ν hf hb n
  let d x := (∫ y, f (x,y) ∂ν) - (n:ℝ)⁻¹ * ∑ i, f (x,u i)
  have hd : Continuous d :=
    (continuous_mean hf).sub (continuous_const.mul
      (continuous_finsetSum _ fun _ _ => hf.comp (continuous_id.prodMk continuous_const)))
  refine ⟨u,small_error hd hε ?_⟩
  have he (x) : ((∑ i, f (x,u i)) - n * ∫ y, f (x,y) ∂ν)^2 = (n:ℝ)^2 * d x ^ 2 := by
    unfold d
    field_simp
    ring
  simp_rw [he] at hu
  rw [integral_const_mul] at hu
  exact le_of_mul_le_mul_left
    (hu.trans ((mul_le_mul_of_nonneg_left hv hn.le).trans_eq (by ring))) (pow_pos hn _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Compact
end
