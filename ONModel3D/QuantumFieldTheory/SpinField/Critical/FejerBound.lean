module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.InverseSquare
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Probe

/-! Control the susceptibility by the axial Fourier profile. The
large-frequency contribution uses orthogonality on one period cell.
On the inner ball the inverse-square estimate costs only one power of
the radius after integration. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical

open Filter MeasureTheory QFTInfra.Foundation StatisticalMechanics.PhaseDiagram

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {F : ℝ → ℝ} {w : Point 2 → ℝ} {n : ℕ}

theorem AxialProfile.box_bound (h : AxialProfile w F) (hs : SpinSpectrum ν w)
    (hw : ∀ᵐ p ∂(volume : Measure (Point 2)), p ∉ frequencyCell → w p = 0)
    (hn : 0 < n) (S : Finset Site) :
    spinForm ν S (fun _ => 1) ≤ F (n:ℝ)⁻¹ *
      ((S.card : ℝ) * volume.real frequencyCell +
        (n:ℝ)⁻¹ ^ 3 * (S.card : ℝ)^2 * inverseSquareMass) := by
  let P := frequencyPolynomial S (fun _ => 1)
  let r := (n:ℝ)⁻¹
  let B := Metric.closedBall (0 : Point 2) r
  let u (p : Point 2) := F r * ‖P p‖^2
  let K := r^2 * F r * (S.card : ℝ)^2
  let v (p : Point 2) := K * inverseSquare p
  have hF : 0 ≤ F r := h.nonneg _ (inv_scale_mem hn)
  have hK : 0 ≤ K := by unfold K; positivity
  have hB : MeasurableSet B := Metric.isClosed_closedBall.measurableSet
  have hc : Continuous u :=
    ((continuous_frequencyPolynomial S (fun _ => 1)).norm.pow 2).const_mul _
  have hi : Integrable (frequencyCell.indicator u) :=
    (hc.continuousOn.integrableOn_compact frequencyCell_compact).integrable_indicator
      frequencyCell_compact.measurableSet
  have hv : IntegrableOn v B := (integrableOn_inverseSquare r).const_mul K
  have hj : Integrable (B.indicator v) := hv.integrable_indicator hB
  have hb : (fun p => w p * ‖P p‖^2) ≤ᵐ[volume]
      fun p => frequencyCell.indicator u p + B.indicator v p := by
    filter_upwards [hw,h.high hn] with p hwp htop
    by_cases hc' : p ∈ frequencyCell
    · rw [Set.indicator_of_mem hc']
      have hle := mul_le_mul_of_nonneg_right htop (sq_nonneg ‖P p‖)
      rw [add_mul] at hle
      refine hle.trans (add_le_add le_rfl ?_)
      by_cases hp : p ∈ B
      · rw [Set.indicator_of_mem hp,Set.indicator_of_mem hp]
        have hnorm := pow_le_pow_left₀ (norm_nonneg _) (norm_frequencyPolynomial_le S p) 2
        change r^2 * F r * inverseSquare p * _ ≤ K * inverseSquare p
        exact (mul_le_mul_of_nonneg_left hnorm
          (mul_nonneg (mul_nonneg (sq_nonneg _) hF) (inverseSquare_nonneg _))).trans_eq
          (by unfold K; ring)
      · rw [Set.indicator_of_notMem hp,Set.indicator_of_notMem hp,zero_mul]
    · rw [hwp hc',zero_mul,Set.indicator_of_notMem hc',zero_add]
      exact Set.indicator_nonneg (fun x _ => mul_nonneg hK (inverseSquare_nonneg x)) _
  rw [hs.parseval]
  refine (integral_mono_ae (hs.integrable_polynomial _ _) (hi.add hj) hb).trans_eq ?_
  simp only [Pi.add_apply]
  rw [integral_add hi hj,integral_indicator frequencyCell_compact.measurableSet,integral_indicator hB]
  unfold u v P B
  rw [integral_const_mul,integral_frequencyPolynomial_sq,integral_const_mul,
    integral_inverseSquare (show 0 < r by unfold r; positivity)]
  unfold K r
  ring

theorem box_double_card_le (hn : 0 < n) :
    ((box (2*n)).card : ℝ) ≤ 125 * (n : ℝ)^3 := by
  have hh : (box (2*n)).card ≤ (5*n)^3 := by
    rw [box, Fintype.card_piFinset, Fin.prod_const, Int.card_Icc]
    exact Nat.pow_le_pow_left (by omega) _
  have ht : ((box (2*n)).card : ℝ) ≤ ((5:ℝ)*n)^3 := by exact_mod_cast hh
  exact ht.trans_eq (by ring)

theorem susceptibility_le_spinForm (hg : ∀ x, 0 ≤ spinTwoPoint ν x) (hn : 0 < n) :
    (n:ℝ)^3 * susceptibility ν n ≤ spinForm ν (box (2*n)) (fun _ => 1) := by
  have h := one_le_spinForm_of_plateau hg hn (S := box (2*n)) (Finset.Subset.refl _)
    (c := fun _ => amplitude ν n) (fun _ => (amplitude_pos hg hn).le) (fun _ _ => rfl)
  apply le_of_mul_le_mul_left _ (pow_pos (amplitude_pos hg hn) 2)
  rw [amplitude_sq_mul hg hn]
  simpa only [spinForm,one_mul,sq,Finset.mul_sum,mul_assoc] using h

def fejerConstant : ℝ :=
  1 + 125 * volume.real frequencyCell + 125^2 * inverseSquareMass

theorem fejerConstant_pos : 0 < fejerConstant := by
  have := inverseSquareMass_nonneg
  unfold fejerConstant
  positivity

theorem AxialProfile.susceptibility_le (h : AxialProfile w F) (hs : SpinSpectrum ν w)
    (hw : ∀ᵐ p ∂(volume : Measure (Point 2)), p ∉ frequencyCell → w p = 0)
    (hg : ∀ x, 0 ≤ spinTwoPoint ν x) (hn : 0 < n) :
    susceptibility ν n ≤ fejerConstant * F (n:ℝ)⁻¹ := by
  have hc := box_double_card_le hn
  have hK := inverseSquareMass_nonneg
  have hF := h.nonneg _ (inv_scale_mem hn)
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  apply le_of_mul_le_mul_left _ (pow_pos hn' 3)
  refine (susceptibility_le_spinForm hg hn).trans ((h.box_bound hs hw hn _).trans ?_)
  have he : (n:ℝ)⁻¹ ^ 3 * (125 * (n:ℝ)^3)^2 = 125^2 * (n:ℝ)^3 := by
    field_simp
  have h1 := mul_le_mul_of_nonneg_right hc (show 0 ≤ volume.real frequencyCell by positivity)
  have h2 := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Nat.cast_nonneg _) hc 2) (show 0 ≤ (n:ℝ)⁻¹ ^ 3 by positivity)
  rw [he] at h2
  have h3 := add_le_add h1 (mul_le_mul_of_nonneg_right h2 hK)
  unfold fejerConstant
  nlinarith only [mul_le_mul_of_nonneg_right h3 hF,mul_nonneg (pow_nonneg hn'.le 3) hF]

theorem AxialProfile.lowFrequency (h : AxialProfile w F) (hs : SpinSpectrum ν w)
    (hw : ∀ᵐ p ∂(volume : Measure (Point 2)), p ∉ frequencyCell → w p = 0)
    (hg : ∀ x, 0 ≤ spinTwoPoint ν x) :
    LowFrequencyBound ν (fejerConstant*36) (1/3) :=
  h.lowFrequency_of_susceptibility hs fejerConstant_pos.le
    (fun _ hn => h.susceptibility_le hs hw hg hn)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
end
