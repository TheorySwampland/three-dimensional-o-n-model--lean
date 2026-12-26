module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Noise.Variance

/-! A wider centered Gaussian dominates every translated density in a
compact range of means, including the two powers of the record energy. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Noise

open MeasureTheory ProbabilityTheory Finset
open Divergence (observable)

variable {T Ω : Type} [Fintype T] [DecidableEq T] [MeasurableSpace Ω]

def scale (b : ℝ) :=
  (Real.sqrt (2*Real.pi))⁻¹ * Real.exp (b^2/2) * Real.sqrt (2*Real.pi*4)

theorem scale_nonneg (b : ℝ) : 0 ≤ scale b := by
  unfold scale
  positivity

theorem single_bound {a b : ℝ} (h : |a| ≤ b) (x : ℝ) :
    gaussianPDFReal a 1 x ≤ scale b * gaussianPDFReal 0 4 x := by
  have h₀ : a^2 ≤ b^2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h _
  have hr : 0 < Real.sqrt (2*Real.pi*4) := by positivity
  have he : -(x-a)^2/2 ≤ b^2/2 + -x^2/(2*4) := by
    nlinarith only [sq_nonneg (x-2*a), sq_nonneg x, h₀]
  simp only [gaussianPDFReal, scale, NNReal.coe_one, NNReal.coe_ofNat, mul_one, sub_zero]
  rw [← mul_assoc _ (Real.sqrt (2*Real.pi*4))⁻¹, mul_inv_cancel_right₀ hr.ne', mul_assoc,
    ← Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) (by positivity)

def envelopeAt (S : Finset T) (b : ℝ) (x : S → ℝ) : ℝ :=
  scale b ^ S.card * Five.Heat.pdf 2 0 x

omit [Fintype T] [DecidableEq T] in
theorem phi_bound (S : Finset T) {Y : T → ℝ} {b : ℝ} (hb : ∀ i : S, |Y i| ≤ b)
    (x : S → ℝ) : phi S Y x ≤ envelopeAt S b x := by
  have h := prod_le_prod₀ (s := univ) (f := fun i : S => gaussianPDFReal (Y i) 1 (x i))
    (fun _ _ => gaussianPDFReal_nonneg _ _ _) (fun i _ => single_bound (hb i) (x i))
  have hfour : ((2:ℝ)^2).toNNReal = 4 := by norm_num
  simpa only [phi, envelopeAt, Five.Heat.pdf, prod_mul_distrib, prod_const, card_univ,
    Fintype.card_coe, Pi.zero_apply, hfour] using h

omit [Fintype T] [DecidableEq T] in
theorem integrable_envelopeAt (S : Finset T) (b : ℝ) :
    Integrable (fun x => envelopeAt S b x * (1 + observable x ^ 2)) := by
  have h := gaussian_density (0 : S → ℝ) (show (0:ℝ) < 2 by norm_num)
  have hm := memLp_gaussian (0 : S → ℝ) ((2:ℝ)^2).toNNReal
  have hi := (h.integrable ((integrable_const (1:ℝ)).add hm.integrable_sq)).const_mul
    (scale b ^ S.card)
  simpa only [envelopeAt, mul_assoc, Pi.add_apply] using hi

omit [DecidableEq T] [MeasurableSpace Ω] in
theorem envelope [TopologicalSpace Ω] [CompactSpace Ω] (S : Finset T)
    {Y : Ω → T → ℝ} (hY : Continuous Y) :
    ∃ b : (S → ℝ) → ℝ, Integrable b ∧
      ∀ ω x, phi S (Y ω) x * (1 + observable x ^ 2) ≤ b x := by
  obtain ⟨M,hM⟩ := isCompact_univ.exists_bound_of_continuousOn hY.continuousOn
  exact ⟨_,integrable_envelopeAt S M, fun ω x => mul_le_mul_of_nonneg_right
    (phi_bound S (Y := Y ω) (fun i => (norm_le_pi_norm (Y ω) (i:T)).trans
      (hM ω (Set.mem_univ _))) x) (by positivity)⟩

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Noise
end
