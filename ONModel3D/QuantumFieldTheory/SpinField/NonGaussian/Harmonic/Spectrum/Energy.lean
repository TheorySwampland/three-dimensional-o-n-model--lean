module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Spectrum.Measure

/-! Finite exponential moments control compact sets and the zero energy face of each spectrum. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Spectrum

open Filter MeasureTheory QFTInfra.Foundation NonzeroQFT Set
open Critical.Rotation (EnergyPoint Plane)
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (coordinatePacketTransverse coordinatePacketTransverse_at_normal coordinateFieldMirror
    packetEnergyFourierKernel packetEnergyFourier)
open Pair (Mode profile axisPoint)
open scoped Topology InnerProductSpace ENNReal
variable {α : Type*} {f : Filter α} {v : α → ℕ}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {η t s d : ℝ} {b : Mode}

variable {G : Point 2 → ℝ} {σ : Measure EnergyPoint}

theorem integrable_exp (hf : IsFiniteMeasure (damp σ t)) :
    Integrable (fun q : EnergyPoint => Real.exp (-(t*q.1))) σ := by
  have he : Integrable (fun _ : EnergyPoint => (1:ℝ)) (damp σ t) := integrable_const _
  rw [damp,integrable_withDensity_iff (measurable_weight _)
    (.of_forall fun _ => ENNReal.ofReal_lt_top)] at he
  simpa only [weight,ENNReal.toReal_ofReal (Real.exp_nonneg _),one_mul] using he

theorem Law.integrable (h : Law G σ) (ht : 0 < t) :
    Integrable (fun q : EnergyPoint => Real.exp (-(t*q.1))) σ :=
  integrable_exp (h.finite t ht)

theorem kernel_norm (t : ℝ) (y : Plane) (q : EnergyPoint) :
    ‖packetEnergyFourierKernel t y q‖ = Real.exp (-(t*q.1)) := by
  simp [packetEnergyFourierKernel,Complex.norm_exp]

theorem Law.kernel (h : Law G σ) (ht : 0 < t) (y : Plane) :
    Integrable (packetEnergyFourierKernel t y) σ := by
  refine (h.integrable ht).mono' ?_ (.of_forall fun q => (kernel_norm t y q).le)
  unfold packetEnergyFourierKernel
  fun_prop

theorem Law.bounded (h : Law G σ) (r : ℝ) :
    σ {q | q.1 ≤ r} < ∞ := by
  refine lt_of_le_of_lt (measure_mono ?_)
    ((h.integrable one_pos).measure_ge_lt_top (Real.exp_pos (-r)))
  exact fun q hq => Real.exp_le_exp.mpr (by simpa using hq)

theorem Law.locallyFinite (h : Law G σ) : IsLocallyFiniteMeasure σ := by
  refine ⟨fun q => ⟨{p | p.1 ≤ q.1+1},?_,h.bounded _⟩⟩
  exact (continuous_fst.tendsto q).eventually (ge_mem_nhds (by simp))

theorem time_axis (t : ℝ) : place t 0 = axisPoint t := by
  ext i
  by_cases hi : i = 0 <;> simp [axisPoint,place,Critical.Rotation.axis,hi]

theorem Law.laplace (h : Law G σ) (ht : 0 < t) :
    (∫ q, Real.exp (-(t*q.1)) ∂σ) = G (axisPoint t) := by
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  simpa only [time_axis,packetEnergyFourierKernel,inner_zero_right,Complex.ofReal_zero,
    mul_zero,add_zero,Complex.ofReal_exp] using h.represent t ht 0

theorem Law.positive (h : Law G σ) (hd : Tendsto (fun t => G (axisPoint t)) atTop (𝓝 0)) :
    ∀ᵐ q ∂σ, 0 < q.1 := by
  have hf : σ {q | q.1 ≤ 0} < ∞ := h.bounded 0
  have h0 : σ.real {q | q.1 ≤ 0} ≤ 0 := by
    refine ge_of_tendsto hd ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    rw [← h.laplace ht,← setIntegral_one_eq_measureReal]
    refine le_trans ?_ (setIntegral_le_integral (s := {q | q.1 ≤ 0}) (h.integrable ht)
      (.of_forall fun _ => Real.exp_nonneg _))
    refine setIntegral_mono_on (integrableOn_const hf.ne) (h.integrable ht).integrableOn
      (measurableSet_le measurable_fst measurable_const) ?_
    exact fun q hq => Real.one_le_exp_iff.mpr (neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos ht.le hq))
  have hz : σ {q | q.1 ≤ 0} = 0 := (ENNReal.toReal_eq_zero_iff _).mp
    (le_antisymm h0 ENNReal.toReal_nonneg) |>.resolve_right hf.ne
  simpa only [ae_iff,not_lt] using hz

theorem axis_decay [f.NeBot] (h : Limit.Joint ν η f v) (b : Mode) :
    Tendsto (fun t => profile ν f v b (axisPoint t)) atTop (𝓝 0) := by
  apply Cluster.decay h b
  refine tendsto_atTop_mono (fun t => ?_) tendsto_id
  simpa [axisPoint] using le_trans (le_abs_self t)
    (norm_le_pi_norm (axisPoint t) 0)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Spectrum
end
