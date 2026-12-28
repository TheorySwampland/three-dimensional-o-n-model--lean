module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Physical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Legendre

/-! Start with the radial measures before damping at the crossing
point. Their integrands are `r^E P_l(cos θ)` with a unit singlet vacuum.
A single larger radius supplies the exponential moment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Spectrum

open Real MeasureTheory Filter Branch
open scoped Topology ENNReal

/-- Undamped radial mode in the unit disk. -/
def partialWave (ξ : ℂ) (x : ℝ × ℕ) : ℝ := ‖ξ‖ ^ x.1 * zonal x.2 ξ.arg

/-- The three radial sums with the singlet vacuum restored. -/
def value (μ : Spectrum) (ξ : ℂ) (g : Sector) : ℝ :=
  (if g = .singlet then 1 else 0) + ∫ x, partialWave ξ x ∂μ g

/-- Integrability at a radius strictly above the self-dual value. -/
def Converges (μ : Spectrum) : Prop :=
  ∀ g, ∃ r > radius 0, Integrable (fun x => r ^ x.1) (μ g)

def damping (x : ℝ × ℕ) : ℝ≥0∞ := ENNReal.ofReal (exp (log (radius 0) * x.1))

theorem damping_measurable : Measurable damping := by unfold damping; fun_prop

def damp (μ : Spectrum) : Spectrum := fun g => (μ g).withDensity damping

theorem damp_ac (μ : Spectrum) (g : Sector) : damp μ g ≪ μ g :=
  withDensity_absolutelyContinuous _ _

variable {μ : Spectrum}

theorem Supported.damp (hs : Supported μ) : Supported (Spectrum.damp μ) :=
  fun g => (damp_ac μ g).ae_le (hs g)

theorem Converges.room (hc : Converges μ) : Room (damp μ) := by
  intro g
  obtain ⟨r, hr, hi⟩ := hc g
  have h₀ := (radius_mem 0).1
  refine ⟨log r - log (radius 0), sub_pos.mpr (Real.log_lt_log h₀ hr), ?_⟩
  rw [damp, integrable_withDensity_iff damping_measurable
    (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine hi.congr (Eventually.of_forall fun x => ?_)
  simp only [damping, ENNReal.toReal_ofReal (exp_nonneg _), ← Real.exp_add,
    Real.rpow_def_of_pos (h₀.trans hr), sub_mul, sub_add_cancel]

private theorem physical_damping (Δ : ℝ) {z : ℂ} (hz : Regular z) (x : ℝ × ℕ) :
    (damping x).toReal * physicalMode Δ z x =
      exp (-(4 * Δ * z.re)) * partialWave (rho z) x := by
  have hp : 0 < ‖rho z‖ := norm_pos_iff.mpr (Complex.slitPlane_ne_zero hz.target)
  rw [damping, ENNReal.toReal_ofReal (exp_nonneg _), physicalMode, partialWave, angular_cos,
    Real.rpow_def_of_pos hp, ← mul_assoc, ← mul_assoc, ← exp_add, ← exp_add]
  congr 2
  ring

theorem physical_eq (μ : Spectrum) (Δ : ℝ) {z : ℂ} (hz : Regular z) (g : Sector) :
    physical (damp μ) Δ z g = exp (-(4 * Δ * z.re)) * value μ (rho z) g := by
  rw [physical, damp, integral_withDensity_eq_integral_toReal_smul damping_measurable
    (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [smul_eq_mul, physical_damping Δ hz, integral_const_mul, value, mul_add]
  congr 1
  split
  · simp [physicalMode, angular]
  · simp

/-- Ratio of products of the two pair distances before and after the
exchange of points one and three. -/
def ratio (ξ : ℂ) : ℝ := 4 * ‖ξ‖ / ‖1 - ξ‖ ^ 2

theorem ratio_eq {z : ℂ} (hz : Regular z) : ratio (rho z) = exp (4 * z.re) := by
  have he := congrArg norm hz.odds
  have hz4 : (4 * z).re = 4 * z.re := by rw [Complex.mul_re]; norm_num
  simpa only [ratio, norm_div, norm_mul, norm_pow, Complex.norm_ofNat, Complex.norm_exp,
    hz4] using he

/-- Crossing before the common external factor is extracted. -/
def Exchanges (μ : Spectrum) (Δ : ℝ) : Prop :=
  ∀ᶠ z in 𝓝 (0 : ℂ),
    value μ (rho z) .singlet + value μ (rho z) .odd =
      ratio (rho z) ^ (2 * Δ) * (value μ (rho (-z)) .singlet + value μ (rho (-z)) .odd) ∧
    value μ (rho z) .singlet - value μ (rho z) .odd =
      ratio (rho z) ^ (2 * Δ) * value μ (rho (-z)) .charged

variable {Δ e : ℝ}

theorem Exchanges.plane (h : Exchanges μ Δ) : CrossesPlane (damp μ) Δ := by
  have ht : Tendsto (fun z : ℂ => -z) (𝓝 0) (𝓝 0) := by
    simpa only [neg_zero] using continuous_neg.tendsto (0 : ℂ)
  filter_upwards [regular_near, ht.eventually regular_near, h] with z hz hn he
  have hw : exp (-(4 * Δ * z.re)) * ratio (rho z) ^ (2 * Δ) = exp (-(4 * Δ * (-z).re)) := by
    rw [ratio_eq hz, Real.rpow_def_of_pos (exp_pos _), Real.log_exp, ← Real.exp_add, Complex.neg_re]
    congr 1
    ring
  simp only [physical_eq μ Δ hz, physical_eq μ Δ hn, ← mul_add, ← mul_sub]
  rw [he.1, he.2, ← mul_assoc, hw, ← mul_assoc, hw]
  exact ⟨rfl, rfl⟩

theorem Exchanges.strict_upper (h : Exchanges μ Δ) (hs : Supported μ) (hc : Converges μ)
    (hl : 1 / 2 < Δ) (hu : Δ ≤ 3 / 4) (he : ∀ᵐ x ∂μ .singlet, e ≤ x.1) :
    e < min (4 * Δ) (11 / 4) :=
  (h.plane.reflects hs.damp hc.room).strict_upper hs.damp hc.room hl hu
    ((damp_ac μ .singlet).ae_le he)

theorem Exchanges.scalar_band (h : Exchanges μ Δ) (hs : Supported μ) (hc : Converges μ)
    (hl : 1 / 2 < Δ) (hu : Δ ≤ 3 / 4) :
    0 < μ .singlet {x | x.2 = 0 ∧ 1 ≤ x.1 ∧ x.1 < min (4 * Δ) (11 / 4)} := by
  have hp := (h.plane.reflects hs.damp hc.room).scalar_band hs.damp hc.room hl hu
  exact pos_iff_ne_zero.mpr fun hz => hp.ne' (damp_ac μ .singlet hz)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Spectrum
