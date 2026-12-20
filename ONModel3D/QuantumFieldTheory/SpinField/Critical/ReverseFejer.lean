module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.FejerBound
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Overlap
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! The reverse Fejér estimate and the sliding comparison in
infrared/scale.md. On the low-frequency cube the sum over the positive
sample box has real part at least half its cardinality. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical

open Filter MeasureTheory QFTInfra.Foundation StatisticalMechanics.PhaseDiagram
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticePoint)

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {n m : ℕ} {w : Point 2 → ℝ} {F : ℝ → ℝ}

theorem sampleBox_sub_mem {x y : Site} (hx : x ∈ sampleBox n) (hy : y ∈ sampleBox n) :
    y - x ∈ box n := by
  refine Fintype.mem_piFinset.mpr fun i => Finset.mem_Icc.mpr ?_
  have h := Finset.mem_Ico.mp (Fintype.mem_piFinset.mp hx i)
  have k := Finset.mem_Ico.mp (Fintype.mem_piFinset.mp hy i)
  rw [Pi.sub_apply]
  omega

theorem spinForm_sampleBox_le (hg : ∀ x, 0 ≤ spinTwoPoint ν x) (n : ℕ) :
    spinForm ν (sampleBox n) (fun _ => 1) ≤ (n:ℝ)^3 * susceptibility ν n := by
  have h := Finset.sum_le_card_nsmul (sampleBox n)
    (fun x => ∑ y ∈ sampleBox n, spinTwoPoint ν (y-x)) (susceptibility ν n)
    (fun _ hx => sum_spinTwoPoint_le hg fun _ hy => sampleBox_sub_mem hx hy)
  simpa only [spinForm, one_mul, nsmul_eq_mul, sampleBox_card,Nat.cast_pow] using h

private theorem re_planeWave_sampleBox (hn : 0 < n) {p : Point 2}
    (hp : ‖p‖ ≤ (n:ℝ)⁻¹ / 3) {z : Site} (hz : z ∈ sampleBox n) :
    1/2 ≤ (planeWave p (latticePoint 1 z)).re := by
  have hb (i : Fin 3) : |p i * (z i : ℝ)| ≤ 1/3 := by
    have hi := Finset.mem_Ico.mp (Fintype.mem_piFinset.mp hz i)
    have hj : |(z i : ℝ)| ≤ n := abs_le.mpr (by exact_mod_cast
      (show -(n:ℤ) ≤ z i ∧ z i ≤ (n:ℤ) by omega))
    rw [abs_mul,← Real.norm_eq_abs]
    refine (mul_le_mul ((norm_le_pi_norm p i).trans hp) hj (abs_nonneg _) (by positivity)).trans_eq ?_
    field_simp
  have h : |∑ i, p i * (z i : ℝ)| ≤ 1 :=
    (Finset.abs_sum_le_sum_abs _ _).trans <| (Finset.sum_le_sum (fun i _ => hb i)).trans
      (by norm_num)
  simp only [planeWave,latticePoint,one_mul,Complex.exp_ofReal_mul_I_re]
  refine le_trans ?_ Real.one_sub_sq_div_two_le_cos
  nlinarith only [sq_le_sq.mpr (h.trans (le_abs_self 1))]

theorem sampleBox_polynomial_lower (hn : 0 < n) {p : Point 2}
    (hp : ‖p‖ ≤ (n:ℝ)⁻¹ / 3) :
    (n:ℝ)^3/2 ≤ ‖frequencyPolynomial (sampleBox n) (fun _ => 1) p‖ := by
  refine le_trans ?_ (Complex.re_le_norm _)
  simp only [frequencyPolynomial,Complex.ofReal_one,mul_one,Complex.re_sum]
  have h := Finset.sum_le_sum (s := sampleBox n) fun _ hz => re_planeWave_sampleBox hn hp hz
  rw [Finset.sum_const,nsmul_eq_mul,sampleBox_card,Nat.cast_pow] at h
  exact (by ring : (n:ℝ)^3/2 = (n:ℝ)^3 * (1/2)).le.trans h

theorem AxialProfile.le_susceptibility (h : AxialProfile w F) (hs : SpinSpectrum ν w)
    (hg : ∀ x, 0 ≤ spinTwoPoint ν x) (hn : 0 < n) :
    F (n:ℝ)⁻¹ ≤ 54 * susceptibility ν n := by
  let r := (n:ℝ)⁻¹ / 3
  let B := Metric.closedBall (0 : Point 2) r
  let P := frequencyPolynomial (sampleBox n) (fun _ => 1)
  let c := F (n:ℝ)⁻¹ / 4 * ((n:ℝ)^3 / 2)^2
  have hB : MeasurableSet B := Metric.isClosed_closedBall.measurableSet
  have hr : 0 ≤ r := by unfold r; positivity
  have hi := hs.integrable_polynomial (sampleBox n) (fun _ => 1)
  have hl : (fun _ => c) ≤ᵐ[volume.restrict B] fun p => w p * ‖P p‖^2 := by
    filter_upwards [ae_restrict_mem hB,ae_restrict_of_ae h.lower,
      ae_restrict_of_ae ae_frequency_pos,ae_restrict_of_ae hs.nonneg] with p hp hw hpos hw0
    have hp' : ‖p‖ ≤ (n:ℝ)⁻¹ / 3 := by simpa [B,Metric.mem_closedBall] using hp
    have hi' := inv_scale_mem hn
    have hu : 3 * ‖p‖ ≤ (n:ℝ)⁻¹ := by linarith
    have hf := h.decreasing ⟨by positivity,hu.trans hi'.2⟩ hi' hu
    have hx := hw hpos (by linarith [hi'.2])
    exact mul_le_mul (by linarith : F (n:ℝ)⁻¹ / 4 ≤ w p)
      (pow_le_pow_left₀ (by positivity) (sampleBox_polynomial_lower hn hp') 2)
      (sq_nonneg _) hw0
  have hc : IntegrableOn (fun _ => c) B volume :=
    continuous_const.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  have hlow := setIntegral_mono_ae_restrict hc hi.integrableOn hl
  have hb := setIntegral_le_integral (s := B) hi (by
    filter_upwards [hs.nonneg] with p hp using mul_nonneg hp (sq_nonneg _))
  have htop := spinForm_sampleBox_le hg n
  rw [hs.parseval] at htop
  have hfin := hlow.trans (hb.trans htop)
  unfold B at hfin
  rw [setIntegral_const,smul_eq_mul,Measure.real,Real.volume_pi_closedBall _ hr,
    ENNReal.toReal_ofReal (by positivity)] at hfin
  change (2 * r)^3 * c ≤ _ at hfin
  have he : (2*r)^3 * c = (n:ℝ)^3 / 54 * F (n:ℝ)⁻¹ := by
    unfold r c
    field_simp
    ring
  rw [he] at hfin
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (n:ℝ)^3)
  linarith only [hfin]

/-- A single scale-independent constant compares all larger boxes. -/
def slidingConstant : ℝ := 54 * fejerConstant

theorem slidingConstant_pos : 0 < slidingConstant :=
  mul_pos (by norm_num) fejerConstant_pos

theorem AxialProfile.sliding (h : AxialProfile w F) (hs : SpinSpectrum ν w)
    (hw : ∀ᵐ p ∂(volume : Measure (Point 2)), p ∉ frequencyCell → w p = 0)
    (hg : ∀ x, 0 ≤ spinTwoPoint ν x) (hn : 0 < n) (hnm : n ≤ m) :
    susceptibility ν m / (m:ℝ)^2 ≤ slidingConstant * (susceptibility ν n / (n:ℝ)^2) := by
  have hm := hn.trans_le hnm
  have hle : (m:ℝ)⁻¹ ≤ (n:ℝ)⁻¹ :=
    (inv_le_inv₀ (by positivity) (by positivity)).mpr (by exact_mod_cast hnm)
  have ht := h.weighted (inv_scale_mem hm) (inv_scale_mem hn) hle
  calc
    _ ≤ fejerConstant * ((m:ℝ)⁻¹ ^ 2 * F (m:ℝ)⁻¹) := by
      rw [div_eq_mul_inv,inv_pow,mul_comm ((m:ℝ)^2)⁻¹,← mul_assoc]
      exact mul_le_mul_of_nonneg_right (h.susceptibility_le hs hw hg hm) (by positivity)
    _ ≤ fejerConstant * ((n:ℝ)⁻¹ ^ 2 * F (n:ℝ)⁻¹) :=
      mul_le_mul_of_nonneg_left ht fejerConstant_pos.le
    _ ≤ fejerConstant * ((n:ℝ)⁻¹ ^ 2 * (54 * susceptibility ν n)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (h.le_susceptibility hs hg hn) (sq_nonneg _)) fejerConstant_pos.le
    _ = _ := by rw [slidingConstant,div_eq_mul_inv,inv_pow]; ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
end
