module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation.Cosh
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation.Disk
public import NonzeroQFT.SpectralPacketUncompact
public import NonzeroQFT.SpectralSupport

/-! The positive spectral measure projected to one spatial momentum,
with the weight exp(-tE). The continuation of the original packet coefficient
gives a uniform cosh bound on every smaller relative radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation

open MeasureTheory Filter Set NonzeroQFT
open ConstructiveQFT.Model.Ising3D.ScalingLimit (packetEnergyFourier packetEnergyFourierKernel)
open scoped Topology

abbrev EnergyPoint := ℝ × EuclideanSpace ℝ (Fin 2)

def timeDensity (t : ℝ) (q : EnergyPoint) : ENNReal := ENNReal.ofReal (Real.exp (-(t*q.1)))

theorem measurable_timeDensity (t : ℝ) : Measurable (timeDensity t) := by
  unfold timeDensity
  fun_prop

theorem timeDensity_finite (t : ℝ) (μ : Measure EnergyPoint) :
    ∀ᵐ q ∂μ, timeDensity t q < ⊤ := Eventually.of_forall fun _ => ENNReal.ofReal_lt_top

def marginal (μ : FiniteMeasure EnergyPoint) (i : Fin 2) (t : ℝ) : Measure ℝ :=
  (μ.toMeasure.withDensity (timeDensity t)).map fun q => q.2 i

variable {μ : FiniteMeasure EnergyPoint} {i : Fin 2} {t r s d ρ : ℝ}

theorem marginal_finite (hμ : ∀ᵐ q ∂μ.toMeasure, 0 ≤ q.1) (ht : 0 ≤ t) :
    IsFiniteMeasure (marginal μ i t) := by
  have hi : IsFiniteMeasure (μ.toMeasure.withDensity (timeDensity t)) := by
    apply isFiniteMeasure_of_le μ.toMeasure
    calc
      _ ≤ μ.toMeasure.withDensity 1 := by
        apply withDensity_mono
        filter_upwards [hμ] with q hq
        change ENNReal.ofReal (Real.exp (-(t*q.1))) ≤ 1
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal
          (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg ht hq)))
      _ = μ.toMeasure := withDensity_one
  unfold marginal
  infer_instance

theorem marginal_charFun (μ : FiniteMeasure EnergyPoint) (i : Fin 2) (t x : ℝ) :
    charFun (marginal μ i t) x = packetEnergyFourier μ t (EuclideanSpace.single i x) := by
  rw [charFun_apply_real,marginal,integral_map (by fun_prop) (by fun_prop),
    integral_withDensity_eq_integral_toReal_smul (measurable_timeDensity t)
      (timeDensity_finite t μ.toMeasure)]
  apply integral_congr_ae
  filter_upwards with q
  simp only [timeDensity,ENNReal.toReal_ofReal (Real.exp_nonneg _),Complex.real_smul,
    Complex.ofReal_exp,packetEnergyFourierKernel,EuclideanSpace.inner_single_right,
    starRingEnd_apply,star_trivial,Complex.ofReal_mul,← Complex.exp_add]
  congr 1
  ring

def weightedCosh (t r : ℝ) (i : Fin 2) (q : EnergyPoint) : ℝ :=
  Real.exp (-(t*q.1)) * Real.cosh (r*q.2 i)

theorem marginal_cosh (hi : Integrable (fun p => Real.cosh (r*p)) (marginal μ i t)) :
    Integrable (weightedCosh t r i) μ.toMeasure ∧
      (∫ q, weightedCosh t r i q ∂μ.toMeasure) = ∫ p, Real.cosh (r*p) ∂marginal μ i t := by
  have hm : Measurable (fun q : EnergyPoint => q.2 i) := by fun_prop
  unfold marginal at hi ⊢
  constructor
  · rw [integrable_map_measure hi.aestronglyMeasurable hm.aemeasurable,
      integrable_withDensity_iff (measurable_timeDensity t) (timeDensity_finite _ _)] at hi
    unfold weightedCosh
    simpa only [Function.comp_apply,timeDensity,ENNReal.toReal_ofReal (Real.exp_nonneg _),
      mul_comm] using hi
  · rw [integral_map hm.aemeasurable hi.aestronglyMeasurable,
      integral_withDensity_eq_integral_toReal_smul (measurable_timeDensity t)
        (timeDensity_finite t μ.toMeasure)]
    simp only [weightedCosh,timeDensity,ENNReal.toReal_ofReal (Real.exp_nonneg _),smul_eq_mul]

def spatialTrace (μ : FiniteMeasure EnergyPoint) (i : Fin 2) (d u v : ℝ) : ℂ :=
  packetEnergyFourier μ (d+(u+v)/2) (EuclideanSpace.single i ((u-v)/2))

/-- Only the common real quadrant is used to identify the Fourier transform.
The complex branches come from reflected matrix elements and remain bounded
even when their real transverse parameter is negative. -/
def PacketTrace (μ : FiniteMeasure EnergyPoint) (i : Fin 2) (d : ℝ)
    (p : ℝ → ℝ → ℂ) : Prop :=
  ∀ u v : ℝ, 0 < u → 0 < v → p u v = spatialTrace μ i d u v

variable {p : ℝ → ℝ → ℂ}

theorem Cross.disk_characteristic (h : Cross rightPlane p) (hp : PacketTrace μ i d p)
    (hs : 0 < s) :
    (fun x : ℝ => diskValue p s x) =ᶠ[𝓝 0] charFun (marginal μ i (d+s)) := by
  filter_upwards [Metric.ball_mem_nhds (0:ℝ) hs] with x hx
  have hx' : |x| < s := by simpa using hx
  rw [h.disk_real hx',hp _ _ (by linarith [(abs_lt.mp hx').1]) (sub_pos.mpr (abs_lt.mp hx').2),
    marginal_charFun,spatialTrace]
  rw [show (s+x+(s-x))/2 = s by ring,show (s+x-(s-x))/2 = x by ring]

theorem Cross.weighted_cosh (h : Cross rightPlane p) (hp : PacketTrace μ i d p) (hd : 0 ≤ d)
    (hμ : ∀ᵐ q ∂μ.toMeasure, 0 ≤ q.1) (hρ : 0 ≤ ρ) (hρ' : ρ < 1) :
    ∃ C : ℝ, ∀ s : ℝ, 0 < s →
      Integrable (weightedCosh (d+s) (ρ*s) i) μ.toMeasure ∧
        (∫ q, weightedCosh (d+s) (ρ*s) i q ∂μ.toMeasure) ≤ C := by
  obtain ⟨C,_,hC⟩ := h.disk_bound hρ hρ'
  refine ⟨C,fun s hs => ?_⟩
  have := marginal_finite (i := i) hμ (add_nonneg hd hs.le)
  have hr : |ρ*s| < s := by
    rw [abs_of_nonneg (mul_nonneg hρ hs.le)]
    exact mul_lt_of_lt_one_left hs hρ'
  obtain ⟨hi,hb⟩ := cosh_bound (h.disk_diff hs) (h.disk_characteristic hp hs) hr
    (C := C) (by rw [abs_of_nonneg (mul_nonneg hρ hs.le)]; exact hC s hs)
  exact ⟨(marginal_cosh hi).1,(marginal_cosh hi).2.trans_le hb⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation
end
