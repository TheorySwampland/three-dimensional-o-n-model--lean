module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Projection
import ONModel3D.StatisticalMechanics.PhaseDiagram.Magnetization

/-! Degenerate transverse law in one spin dimension. The zero covariance does
not by itself prove convergence of the centered lattice field. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase

open Filter MeasureTheory ProbabilityTheory QFTInfra.Foundation
open scoped Topology InnerProductSpace

variable {N : ℕ+}

/-- The deterministic zero field on the same strong dual as the target. -/
def zeroLaw (N : ℕ+) : FieldLaw N := ⟨Measure.dirac 0, inferInstance⟩

theorem transverseFreeField_one_iff (e : Spin 1) (α : ℝ) (μ : FieldLaw 1) :
    IsTransverseFreeField e α μ ↔
      ∀ f : SpinTest 1, ∀ᵐ ω ∂μ.toMeasure, ω f = 0 := by
  constructor
  · exact fun h f => eval_ae_zero_of_kernel_zero h f (transverseKernel_one e f f)
  intro h
  constructor
  · intro f
    constructor
    · have he : (fun ω : Field 1 => ω f) =ᵐ[μ.toMeasure] fun _ => (0 : ℝ) := h f
      rw [Measure.map_congr he, Measure.map_const, measure_univ, one_smul]
      infer_instance
    · exact integral_eq_zero_of_ae (h f)
  · intro f g
    simp only [transverseKernel_one, Pi.zero_apply, integral_zero, mul_zero]
    refine ⟨integrable_zero _ _ _, integral_eq_zero_of_ae ?_⟩
    filter_upwards [h f] with ω hω
    simp [hω]

theorem transverseFreeField_zeroLaw (e : Spin 1) (α : ℝ) :
    IsTransverseFreeField e α (zeroLaw 1) := by
  apply (transverseFreeField_one_iff _ _ _).mpr
  intro f
  change ∀ᵐ ω ∂Measure.dirac (0 : Field 1), ω f = 0
  simp

theorem mixedMoment_zeroLaw {n : ℕ} (f : Fin (n+1) → SpinTest N) :
    mixedMoment (zeroLaw N) f = 0 := by
  change (∫ ω, ∏ i, ω (f i) ∂Measure.dirac (0 : Field N)) = 0
  rw [integral_dirac]
  exact Finset.prod_eq_zero (Finset.mem_univ (0 : Fin (n+1))) rfl

/-- The zero-order moment is always one. For the Dirac limit, precisely the
positive-order mixed moments must vanish. -/
theorem hasFieldLimit_zeroLaw_iff {ι : Type} (l : Filter ι) (laws : ι → FieldLaw N) :
    HasFieldLimit l laws (zeroLaw N) ↔
    Tendsto laws l (𝓝 (zeroLaw N)) ∧
      ∀ (n : ℕ) (f : Fin (n+1) → SpinTest N),
        (∀ r, Integrable (fun ω : Field N => ∏ i, ω (f i)) (laws r).toMeasure) ∧
        Tendsto (fun r => mixedMoment (laws r) f) l (𝓝 0) := by
  constructor
  · rintro ⟨ht,h⟩
    refine ⟨ht, fun n f => ⟨(h _ f).2.1, ?_⟩⟩
    simpa only [mixedMoment_zeroLaw] using (h _ f).2.2
  rintro ⟨ht,h⟩
  refine ⟨ht, fun n f => ⟨?_, ?_⟩⟩
  · change Integrable (fun ω : Field N => ∏ i, ω (f i)) (Measure.dirac (0 : Field N))
    exact integrable_dirac (by simp)
  · cases n with
    | zero =>
      simp only [mixedMoment, Finset.univ_eq_empty, Finset.prod_empty, integral_const,
        probReal_univ, one_smul]
      exact ⟨fun _ => integrable_const _, tendsto_const_nhds⟩
    | succ n =>
      rw [mixedMoment_zeroLaw]
      exact h n f

theorem amplitude_one_div {β m : ℝ} (hβ : 0 < β) (hm : 0 < m) (e : Spin N)
    {ν : ProbabilityMeasure (SpinConfiguration N)} (hmag : magnetization ν = m • e.val) :
    0 < 1 / β ∧ m ^ 2 ≤ β * (1 / β) ∧ β * (1 / β) ≤ 1 := by
  have h := StatisticalMechanics.PhaseDiagram.norm_magnetization_le_one ν
  rw [hmag, norm_smul, Real.norm_eq_abs, abs_of_pos hm, norm_eq_of_mem_sphere, mul_one] at h
  rw [one_div, mul_inv_cancel₀ hβ.ne']
  exact ⟨inv_pos.mpr hβ, pow_le_one₀ hm.le h, le_rfl⟩

/-- For one spin component it suffices to prove full convergence to the zero
field. The amplitude may be fixed independently of the limiting law. -/
theorem goldstone_one_of_zero_limit (β : ℝ) (hβ : 0 < β)
    (ν : ProbabilityMeasure (SpinConfiguration 1))
    (m : ℝ) (hm : 0 < m) (e : Spin 1) (hmag : magnetization ν = m • e.val)
    (F : Scale → SpinConfiguration 1 → Field 1)
    (hF : ∀ R, IsFluctuation (m • e.val) R (F R))
    (hl : HasFieldLimit atTop (fun R => ν.map (F R)) (zeroLaw 1)) :
    ∃ (α : ℝ) (μ : FieldLaw 1) (F : Scale → SpinConfiguration 1 → Field 1),
      0 < α ∧ m ^ 2 ≤ β * α ∧ β * α ≤ 1 ∧
      (∀ R, IsFluctuation (m • e.val) R (F R)) ∧
      HasFieldLimit atTop (fun R => ν.map (F R)) μ ∧ IsTransverseFreeField e α μ := by
  obtain ⟨hp,hlb,hub⟩ := amplitude_one_div hβ hm e hmag
  exact ⟨1/β, zeroLaw 1, F, hp, hlb, hub, hF, hl, transverseFreeField_zeroLaw e _⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase
end
