module

public import ONModel3D.StatisticalMechanics.Stiffness.Compact.Phase
public import ONModel3D.StatisticalMechanics.Stiffness.Mark.Gibbs
public import ONModel3D.StatisticalMechanics.Stiffness.Amplitude.Constant
public import ONModel3D.StatisticalMechanics.Stiffness.Amplitude.Result
public import ONModel3D.StatisticalMechanics.Stiffness.Spin.Result

/-! The transverse amplitude of a phase is the coefficient of the Newton pairing in
the limit of the lattice two-point function against two tests. In the marked
kernel of an aligned phase this function is the mean of the kernel.  -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Compact

open Filter MeasureTheory Amplitude
open Color
open Mark (Axes)
open QuantumFieldTheory.SpinField.OrderedPhase
open QuantumFieldTheory.SpinField.Critical (RealTest)
open Cut (natScale)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
open scoped InnerProductSpace Topology

variable {N : ℕ+} {β A : ℝ} {E : Axes N} {ν : ProbabilityMeasure (SpinConfiguration N)} {e : Spin N}

theorem tendsto_moment (hβ : 0 < β) (hν : IsPhase β ν) (hm : 0 < spontaneousMagnetization N β)
    (he : magnetization ν = spontaneousMagnetization N β • e.val) (hA : HasSpinAmplitude ν e A)
    {v : SpinSpace N} (hv : ‖v‖ = 1) (h0 : ⟪e.val, v⟫_ℝ = 0) (f g : RealTest) :
    Tendsto (fun R : Scale => moment ν v v R f g) atTop (𝓝 (A * newtonPair f g)) := by
  obtain ⟨A', _, _, _, h⟩ := exists_tendsto_moment hβ hν e hm he
  have hp : projector e v v = 1 := by
    rw [projector, h0, mul_zero, sub_zero, real_inner_self_eq_norm_sq, hv, one_pow]
  obtain ⟨F, hF, hr⟩ := hasSpinSymbols hβ hν v v
  obtain ⟨F', hF', hl'⟩ := hA v v
  have hl := tendsto_symbol_of_moment hν.stationary hF hr (h v v)
  have h1 := coefficient_unique hF' hF hl' hl
  have h2 : A = A' := by
    have h3 : A * projector e v v = A' * projector e v v := by exact_mod_cast h1
    simpa only [hp, mul_one] using h3
  have h4 := h v v f g
  rwa [hp, mul_one, ← h2] at h4

/-- The unit axis in the plane of the colours which is orthogonal to the mean. -/
def cross (E : Axes N) : Spin N := ⟨(√2)⁻¹ • (E.q - E.p), by
  have h : ‖E.q - E.p‖ ^ 2 = 2 := by
    rw [@norm_sub_sq_real, E.norm_p, E.norm_q, real_inner_comm, E.orthogonal]
    norm_num
  rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    ← Real.sqrt_sq (norm_nonneg (E.q - E.p)), h]
  exact inv_mul_cancel₀ (by positivity)⟩

theorem inner_cross (ha : IsAligned E ν) : ⟪(cross E).val, magnetization ν⟫_ℝ = 0 := by
  change ⟪(√2)⁻¹ • (E.q - E.p), magnetization ν⟫_ℝ = 0
  rw [real_inner_smul_left, inner_sub_left, ha.equal, sub_self, mul_zero]

theorem inner_direction (ha : IsAligned E ν)
    (he : magnetization ν = spontaneousMagnetization N β • e.val) : ⟪e.val, (cross E).val⟫_ℝ = 0 := by
  have h := inner_cross ha
  rw [he, real_inner_smul_right, real_inner_comm] at h
  refine (mul_eq_zero.mp h).resolve_left fun h1 => ?_
  have h2 := ha.positive
  rw [he, h1, zero_smul, inner_zero_right] at h2
  exact lt_irrefl _ h2

/-- The mean of the marked kernel is the connected kernel of the transverse axis. -/
theorem integral_kernel_eq (hβ : 0 < β) (hν : IsPhase β ν) (ha : IsAligned E ν) (x y : Site) :
    ∫ σ, kernel β 0 (amplitude E.p σ) x y ∂ν.toMeasure =
      spinKernel ν (cross E).val (cross E).val (y - x) := by
  obtain ⟨e, he, hs, hu⟩ := exists_direction hβ hν ha
  have h := integral_kernel E.two_le hs hβ (u := Local.axisP E) (f := cross E) hu.le
    (inner_direction ha he) x y
  simp only [zero_mul] at h
  refine h.trans ?_
  rw [← spinKernel_shift hν.stationary]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  change ⟪(cross E).val, (σ x).val⟫_ℝ * ⟪(cross E).val, (σ y).val⟫_ℝ =
    ⟪(cross E).val, (σ x).val - magnetization ν⟫_ℝ * ⟪(cross E).val, (σ y).val - magnetization ν⟫_ℝ
  rw [inner_sub_right, inner_sub_right, inner_cross ha, sub_zero, sub_zero]

/-- The double sum of the connected kernel against two tests of bounded support. -/
theorem tendsto_pair_sum (hβ : 0 < β) (hν : IsPhase β ν) (ha : IsAligned E ν)
    (he : magnetization ν = spontaneousMagnetization N β • e.val) (hA : HasSpinAmplitude ν e A)
    {L M : ℕ} {f g : RealTest} (hf : Within M f) (hg : Within L g) :
    Tendsto (fun R : ℕ => (∑ x ∈ box (M * R), ∑ y ∈ box (L * R), sample R f x * sample R g y *
      spinKernel ν (cross E).val (cross E).val (y - x)) / (R:ℝ) ^ 5) atTop
        (𝓝 (A * newtonPair f g)) := by
  have hm : 0 < spontaneousMagnetization N β := by
    refine lt_of_le_of_ne (spontaneousMagnetization_mem_Icc N β).1 fun h => ?_
    have h2 := ha.positive
    rw [he, ← h, zero_smul, inner_zero_right] at h2
    exact lt_irrefl _ h2
  have hl := (tendsto_moment hβ hν hm he hA (norm_eq_of_mem_sphere (cross E))
    (inner_direction ha he) f g).comp tendsto_natScale
  refine hl.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with R hR
  have hR0 : (0:ℝ) < R := by exact_mod_cast hR
  have h1 := hasSum_moment hν.stationary (cross E).val (cross E).val (natScale R) f g
  rw [natScale_val hR] at h1
  simp only [← sample_eq hR] at h1
  have h2 := h1.unique (hasSum_sum_of_ne_finset_zero (s := box (M * R) ×ˢ box (L * R))
    fun q hq => by
      rw [Finset.mem_product, not_and_or] at hq
      rcases hq with hq | hq
      · rw [sample_zero hf hR hq, zero_mul, zero_mul]
      · rw [sample_zero hg hR hq, mul_zero, zero_mul])
  rw [Finset.sum_product] at h2
  change moment ν (cross E).val (cross E).val (natScale R) f g = _
  rw [← h2]
  field_simp

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Compact
end
