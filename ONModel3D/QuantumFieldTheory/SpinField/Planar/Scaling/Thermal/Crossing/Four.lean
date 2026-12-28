module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Pattern

/-! Four-point criterion for a single conformal magnetic field. Its
separated moment kernel supplies the three charge patterns in radial
order. The expansion is needed only near the self-dual radius. Neither
crossing nor convergence of differentiated series is an input. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing

open Critical QFTInfra.Foundation Filter MeasureTheory Branch Spectrum
open Critical.Interaction hiding radius
open scoped Topology

/-- Joint radial spectral resolution for the two dipoles and the
equal-charge pair. The measure omits the unit vacuum. No ordering of the
nonvacuum singlet energies relative to the target is prescribed. -/
def Expansion (P : Stress.Four) (Δ : ℝ) (μ : Spectrum) : Prop :=
  ∀ᶠ ξ in 𝓝 ((radius 0 : ℝ) : ℂ),
    (∀ g, Integrable (partialWave ξ) (μ g)) ∧
    pattern P Δ alternating ξ = value μ ξ .singlet + value μ ξ .odd ∧
    pattern P Δ reversed ξ = value μ ξ .singlet - value μ ξ .odd ∧
    pattern P Δ pairedCharge ξ = value μ ξ .charged

variable {μ : Spectrum} {P : Stress.Four} {Δ e : ℝ}

theorem zonal_zero (l : ℕ) : zonal l 0 = 1 := by
  rw [← angular_cos]
  simpa only [mul_zero, Real.cos_zero, pow_zero, moment] using angular_pow l 0 (by omega)

theorem Expansion.converges (h : Expansion P Δ μ) : Converges μ := by
  have ht : Tendsto Complex.ofReal (𝓝[>] (radius 0)) (𝓝 ((radius 0 : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.continuousWithinAt
  obtain ⟨r, hr, hE⟩ := ((eventually_mem_set.mpr self_mem_nhdsWithin).and (ht.eventually h)).exists
  have h₀ : 0 < r := (radius_mem 0).1.trans hr
  intro g
  refine ⟨r, hr, ?_⟩
  refine (hE.1 g).congr (Eventually.of_forall fun x => ?_)
  simp only [partialWave, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h₀,
    Complex.arg_ofReal_of_nonneg h₀.le, zonal_zero, mul_one]

/-- The Möbius transformation implements the exchange directly on the
real kernel. The global sign reversal of the last charge pattern drops
out on taking the real part. -/
theorem Expansion.exchanges (h : Expansion P Δ μ) (hc : Stress.ConformalFour P Δ)
    (hs : Symmetric P) : Exchanges μ Δ := by
  have ht : Tendsto rho (𝓝 0) (𝓝 ((radius 0 : ℝ) : ℂ)) := by
    have he : rho 0 = ↑(radius 0) := by simpa only [Complex.ofReal_zero] using rho_real 0
    rw [← he]
    exact regular_zero.rho_diff.continuousAt
  have hn : Tendsto (fun z : ℂ => -z) (𝓝 0) (𝓝 0) := by
    simpa only [neg_zero] using continuous_neg.tendsto (0 : ℂ)
  filter_upwards [ht.eventually h, hn.eventually (ht.eventually h), Mobius.exchange] with z hz hu hx
  obtain ⟨x, hi, he, he'⟩ := hx
  rw [← hz.2.1, ← hz.2.2.1, ← hu.2.1, ← hu.2.2.2, he, he']
  exact ⟨by simpa only [alternating_swap] using pattern_swap hc hs alternating hi,
    by simpa only [reversed_swap, pattern_neg] using pattern_swap hc hs reversed hi⟩

variable {σ : FieldLaw 2} {M : MomentFamily 2} {K : Kernel 2}

theorem Expansion.of_moments (h : Expansion (K 4) Δ μ) (hm : RepresentsMoments σ M)
    (hk : RepresentsSeparated M K) (hc : Conformal K Δ) : Exchanges μ Δ := by
  refine h.exchanges ?_ (symmetric_of_moments hm hk)
  intro l x hx
  refine ⟨?_, (hc 4 l x hx).2⟩
  simpa only [Nat.cast_ofNat] using (hc 4 l x hx).1

/-- Positive spectral mass strictly below both thresholds, for the
nonvacuum singlet scalar part of the real magnetic dipole. -/
theorem Expansion.scalar_band (h : Expansion (K 4) Δ μ) (hm : RepresentsMoments σ M)
    (hk : RepresentsSeparated M K) (hc : Conformal K Δ) (hs : Supported μ)
    (hl : 1 / 2 < Δ) (hu : Δ ≤ 3 / 4) :
    0 < μ .singlet {x | x.2 = 0 ∧ 1 ≤ x.1 ∧ x.1 < min (4 * Δ) (11 / 4)} :=
  (h.of_moments hm hk hc).scalar_band hs h.converges hl hu

/-- Any lower endpoint of the full nonvacuum singlet spectrum bounds
the energies in the dipole measure from below. This gives the strict
T41 bound for a single conformal field, before full-limit uniqueness. -/
theorem Expansion.strict_upper (h : Expansion (K 4) Δ μ) (hm : RepresentsMoments σ M)
    (hk : RepresentsSeparated M K) (hc : Conformal K Δ) (hs : Supported μ)
    (hl : 1 / 2 < Δ) (hu : Δ ≤ 3 / 4) (he : ∀ᵐ x ∂μ .singlet, e ≤ x.1) :
    e < min (4 * Δ) (11 / 4) :=
  (h.of_moments hm hk hc).strict_upper hs h.converges hl hu he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing
