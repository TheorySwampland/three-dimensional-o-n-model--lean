module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Noise.Definition

/-! A single fixed input. The record is a product of real Gaussian
laws. The choice of variance four will also provide an integrable
envelope for a compact range of means. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Noise

open MeasureTheory ProbabilityTheory Finset
open Divergence (observable)

variable {T Ω : Type} [Fintype T] [DecidableEq T] [MeasurableSpace Ω]

open Five.Heat (pdf noise)
open scoped NNReal

abbrev gaussian (Y : T → ℝ) (v : ℝ≥0) :=
  Measure.pi (fun i => gaussianReal (Y i) v)

abbrev channel (S : Finset T) (Y : T → ℝ) := gaussian (read S Y) 1

omit [Fintype T] [DecidableEq T] in
theorem phi_pos (S : Finset T) (Y : T → ℝ) (x : S → ℝ) : 0 < phi S Y x :=
  prod_pos fun _ _ => gaussianPDFReal_pos _ _ _ one_ne_zero

omit [Fintype T] [DecidableEq T] in
theorem phi_nonneg (S : Finset T) (Y : T → ℝ) (x : S → ℝ) : 0 ≤ phi S Y x :=
  (phi_pos _ _ _).le

omit [Fintype T] [DecidableEq T] in
theorem phi_formula (S : Finset T) (Y : T → ℝ) (x : S → ℝ) :
    phi S Y x = ∏ i : S, (Real.sqrt (2*Real.pi))⁻¹ * Real.exp (-(x i - Y i)^2/2) := by
  simp [phi, gaussianPDFReal]

omit [Fintype T] [DecidableEq T] in
theorem continuous_phi (S : Finset T) : Continuous (Function.uncurry (phi S)) := by
  unfold Function.uncurry phi gaussianPDFReal
  fun_prop

omit [Fintype T] [DecidableEq T] in
theorem continuous_phi_right (S : Finset T) (Y : T → ℝ) : Continuous (phi S Y) :=
  (continuous_phi S).comp (continuous_const.prodMk continuous_id)

omit [Fintype T] [DecidableEq T] in
theorem phi_pdf (S : Finset T) (Y : T → ℝ) : phi S Y = pdf 1 (read S Y) := by
  ext x
  simp [Five.Heat.pdf, phi, read]

omit [DecidableEq T] in
theorem gaussian_density (Y : T → ℝ) {s : ℝ} (hs : 0 < s) :
    Elliptic.Density (gaussian Y (s^2).toNNReal) (pdf s Y) := by
  have hc : Continuous (fun x : T → ℝ => Five.Heat.pdf s Y x) := by
    unfold Five.Heat.pdf gaussianPDFReal
    fun_prop
  refine ⟨?_, hc, Five.Heat.pdf_pos hs Y⟩
  exact (Five.Heat.map_noise s Y).symm.trans (Five.Heat.noise_density hs Y)

omit [DecidableEq T] in
theorem full_density (Y : T → ℝ) : Elliptic.Density (gaussian Y 1) (full Y) := by
  have he := gaussian_density Y one_pos
  have h : pdf 1 Y = full Y := funext fun x => by simp [Five.Heat.pdf, full]
  rw [h] at he
  simpa only [one_pow, Real.toNNReal_one] using he

omit [Fintype T] [DecidableEq T] in
theorem channel_density (S : Finset T) (Y : T → ℝ) :
    Elliptic.Density (channel S Y) (phi S Y) :=
  full_density (read S Y)

omit [Fintype T] [DecidableEq T] in
theorem integrable_channel_iff (S : Finset T) (Y : T → ℝ) (f : (S → ℝ) → ℝ) :
    Integrable f (channel S Y) ↔ Integrable (fun x => phi S Y x * f x) := by
  have h := channel_density S Y
  rw [h.measure, integrable_withDensity_iff_integrable_smul'
    h.continuous.measurable.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (h.pos _).le, smul_eq_mul]

omit [Fintype T] [DecidableEq T] in
theorem integrable_phi (S : Finset T) (Y : T → ℝ) : Integrable (phi S Y) := by
  simpa only [mul_one] using (channel_density S Y).integrable (integrable_const (1:ℝ))

omit [Fintype T] [DecidableEq T] in
theorem integral_phi (S : Finset T) (Y : T → ℝ) : ∫ x, phi S Y x = 1 := by
  simpa only [mul_one, integral_const, probReal_univ, one_smul] using
    ((channel_density S Y).integral (fun _ => 1)).symm

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Noise
end
