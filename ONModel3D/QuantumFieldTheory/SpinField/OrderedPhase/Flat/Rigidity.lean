module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Flat.RigidityWindow
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Spectral.Newton

/-! Rigidity of an invariant continuum profile, for the flat limits of
large-charge/exponent.md. A dilation by two raises the variance by at most the
factor thirty-two of an inverse square. Equality for one compact window with
nonzero integral makes the profile an exact inverse square. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Flat

open Filter MeasureTheory Set QFTInfra.Foundation
open Critical (RealTest windowTransform continuous_windowTransform ae_frequency_pos)
open Spectral
open ConstructiveQFT.Model.Ising3D.ScalingLimit (radius)
open scoped Topology

variable {N : ℕ+} {μ : FieldLaw N} {b : SpinSpace N} {B : ℝ → ℝ} {u : Point 2 → ℝ}

theorem ContinuumProfile.half_le (h : ContinuumProfile μ b B u) {t : ℝ} (ht : 0 < t) :
    B (t / 2) ≤ 4 * B t := by
  have hm : (t / 2) ^ 2 * B (t / 2) ≤ t ^ 2 * B t :=
    h.weighted (mem_Ioi.mpr (half_pos ht)) ht (half_le_self ht.le)
  refine le_of_mul_le_mul_left (a := (t / 2) ^ 2) (hm.trans_eq ?_) (by positivity)
  ring

theorem ContinuumProfile.dilate_le (h : ContinuumProfile μ b B u)
    (hr : Spectral.RotationalVariance μ b) {f g : RealTest} (hf : HasCompactSupport (⇑f))
    (hg : ∀ x, g x = f ((1/2 : ℝ) • x)) :
    (∫ ω, (ω (directionTest b g))^2 ∂μ.toMeasure) ≤
      32 * ∫ ω, (ω (directionTest b f))^2 ∂μ.toMeasure := by
  obtain ⟨hi,hv⟩ := h.variance_dilate hr hf hg
  have hle : (∫ q, B (radius q / 2) * ‖windowTransform f q‖ ^ 2) ≤
      ∫ q, 4 * (B (radius q) * ‖windowTransform f q‖ ^ 2) := by
    refine integral_mono_ae hi (((h.radial hr).integrable f hf).const_mul 4) ?_
    filter_upwards [ae_frequency_pos] with q hq
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (h.half_le (radius_pos (norm_pos_iff.mp hq))) (sq_nonneg _)
  rw [integral_const_mul] at hle
  rw [hv,(h.radial hr).variance f hf]
  linarith

/-- A monotone function invariant under halving is constant. -/
theorem eq_of_half_invariant {φ : ℝ → ℝ} (hm : MonotoneOn φ (Ioi 0))
    (hh : ∀ t : ℝ, 0 < t → φ (t / 2) = φ t) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) : φ s = φ t := by
  wlog hst : s ≤ t generalizing s t
  · exact (this ht hs (le_of_not_ge hst)).symm
  have hn (n : ℕ) : φ (t / 2 ^ n) = φ t := by
    induction n with
    | zero => rw [pow_zero,div_one]
    | succ n ih => rw [pow_succ,← div_div,hh _ (by positivity),ih]
  obtain ⟨n,hn'⟩ := pow_unbounded_of_one_lt (t / s) one_lt_two
  refine le_antisymm (hm hs ht hst) ((hn n).symm.trans_le (hm (mem_Ioi.mpr (by positivity)) hs ?_))
  rw [div_le_iff₀ (by positivity)]
  exact ((div_lt_iff₀' hs).mp hn').le

/-- Equality for one window forces invariance of the profile under halving. -/
theorem ContinuumProfile.half_eq (h : ContinuumProfile μ b B u)
    (hr : Spectral.RotationalVariance μ b) {f g : RealTest} (hf : HasCompactSupport (⇑f))
    (h₀ : (∫ x, f x) ≠ 0) (hg : ∀ x, g x = f ((1/2 : ℝ) • x))
    (he : 32 * (∫ ω, (ω (directionTest b f))^2 ∂μ.toMeasure) ≤
      ∫ ω, (ω (directionTest b g))^2 ∂μ.toMeasure) {t : ℝ} (ht : 0 < t) :
    B (t / 2) = 4 * B t := by
  obtain ⟨hi,hv⟩ := h.variance_dilate hr hf hg
  have hj := ((h.radial hr).integrable f hf).const_mul 4
  let D (t : ℝ) := 4 * B t - B (t / 2)
  let H (q : Point 2) := D (radius q) * ‖windowTransform f q‖ ^ 2
  have hH : H = (fun q => 4 * (B (radius q) * ‖windowTransform f q‖ ^ 2)) -
      fun q => B (radius q / 2) * ‖windowTransform f q‖ ^ 2 := by
    funext q
    simp only [H,D,Pi.sub_apply]
    ring
  have hHi : Integrable H := hH ▸ hj.sub hi
  have hH₀ : 0 ≤ᵐ[volume] H := by
    filter_upwards [ae_frequency_pos] with q hq
    exact mul_nonneg (sub_nonneg.mpr (h.half_le (radius_pos (norm_pos_iff.mp hq)))) (sq_nonneg _)
  have hz : (∫ q, H q) = 0 := by
    refine le_antisymm ?_ (integral_nonneg_of_ae hH₀)
    rw [hH]
    simp only [Pi.sub_apply]
    rw [integral_sub hj hi,integral_const_mul]
    rw [hv,(h.radial hr).variance f hf] at he
    linarith
  have hB := continuousOn_profile h.decreasing h.weighted
  have hD : ContinuousOn D (Ioi 0) := (continuousOn_const.mul hB).sub
    (hB.comp (continuous_id.div_const 2).continuousOn fun s hs => half_pos hs)
  have hHc : ContinuousOn H {q | q ≠ 0} :=
    (hD.comp continuous_radius.continuousOn fun q hq => radius_pos hq).mul
      ((continuous_windowTransform f).norm.pow 2).continuousOn
  have hall : EqOn H 0 {q | q ≠ 0} := Measure.eqOn_open_of_ae_eq
    (ae_restrict_of_ae ((integral_eq_zero_iff_of_nonneg_ae hH₀ hHi).mp hz)) isOpen_ne hHc
    continuousOn_const
  by_contra hne
  have hpos : 0 < D t := lt_of_le_of_ne (sub_nonneg.mpr (h.half_le ht))
    fun hd => hne (sub_eq_zero.mp hd.symm).symm
  refine h₀ (integral_eq_zero_of_eventually hf (t := t) ?_)
  filter_upwards [(hD.continuousAt (Ioi_mem_nhds ht)).eventually (lt_mem_nhds hpos),
    Ioi_mem_nhds ht] with s hs hs'
  have hs₀ : 0 < s := hs'
  have hrad : radius (s • (Pi.single 0 1 : Point 2)) = s := by
    rw [radius_smul hs₀.le]
    simp [radius,Pi.single_apply]
  have hq : s • (Pi.single 0 1 : Point 2) ≠ 0 :=
    smul_ne_zero hs₀.ne' (Pi.single_ne_zero_iff.mpr one_ne_zero)
  have hv' := hall hq
  simp only [H,hrad,Pi.zero_apply] at hv'
  exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp
    ((mul_eq_zero.mp hv').resolve_left hs.ne'))

/-- The profile is then an exact inverse square. -/
theorem ContinuumProfile.spectrum_of_half (h : ContinuumProfile μ b B u)
    (hh : ∀ t : ℝ, 0 < t → B (t / 2) = 4 * B t) : ContinuumSpectrum μ b (B 1) u := by
  have hB {t : ℝ} (ht : 0 < t) : B t = B 1 / t ^ 2 := by
    have he := eq_of_half_invariant h.weighted (fun s hs => by
      simp only [hh s hs]
      ring) ht one_pos
    rw [eq_div_iff (pow_pos ht 2).ne']
    simpa only [one_pow,one_mul,mul_comm] using he
  refine ⟨h.nonneg 1 one_pos,h.measurable,?_,h.variance⟩
  filter_upwards [h.bound,ae_frequency_pos] with q hq hp
  rwa [hB hp,hB (hp.trans_le (norm_le_oneNorm q))] at hq

theorem ContinuumProfile.newton_of_flat (h : ContinuumProfile μ b B u)
    (hr : Spectral.RotationalVariance μ b)
    (hi : ∀ (n : ℕ) (g : Fin n → SpinTest N),
      Integrable (fun ω : Field N => ∏ j, ω (g j)) μ.toMeasure)
    {f g : RealTest} (hf : HasCompactSupport (⇑f)) (h₀ : (∫ x, f x) ≠ 0)
    (hg : ∀ x, g x = f ((1/2 : ℝ) • x))
    (he : 32 * (∫ ω, (ω (directionTest b f))^2 ∂μ.toMeasure) ≤
      ∫ ω, (ω (directionTest b g))^2 ∂μ.toMeasure) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ u v : RealTest, HasCompactSupport (⇑u) → HasCompactSupport (⇑v) →
      (∫ ω, ω (directionTest b u) * ω (directionTest b v) ∂μ.toMeasure) = c * newtonPair u v :=
  ⟨B 1 * (2 * Real.pi) ^ 3,mul_nonneg (h.nonneg 1 one_pos) (by positivity),
    (h.spectrum_of_half fun _ => h.half_eq hr hf h₀ hg he).newton_pair hr hi⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Flat
end
