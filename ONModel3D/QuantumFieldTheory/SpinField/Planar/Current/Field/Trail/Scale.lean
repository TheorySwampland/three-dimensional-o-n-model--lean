module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Trail.Axis

/-! A dimensionless bound for one axial value after interpolation on
twice the box. The scale of the fourth moment uses that same unknown
positive-field axial value. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Trail

open NonGaussian Threshold Qualification
open IntegerCharge.Growth.History (State)
open StatisticalMechanics.PhaseDiagram.Decay (axis)

variable {ν : State} {δ A h N K : ℝ} {s : ℕ}

theorem neutral_lower (hν : IsFreeBoundaryState betaChi ν) (hh : 0 < h) (x : Site) :
    Charge.kernel ν x ≤ Charge.kernel (state h) x := by
  simpa only [Bridge.fourPoint,Charge.kernel,sq,div_mul_div_comm] using Split.triple_mono hν hh x x

theorem axial_pos (hν : IsFreeBoundaryState betaChi ν) (hh : 0 < h) (s : ℕ) :
    0 < Charge.axial (state h) s :=
  (kernel_pos hν (axis s)).trans_le (neutral_lower hν hh _)

/-- Natural time scale in the positive field. -/
def clock (s : ℕ) (h : ℝ) := (s:ℝ)^3 * Real.sqrt (Charge.axial (state h) s)

private theorem clock_div (hν : IsFreeBoundaryState betaChi ν) (hh : 0 < h)
    (hs : 1 ≤ s) (K : ℝ) :
    K * clock s h ^ 4 / (N * clock s h) ^ 2 =
      (s:ℝ)^6 * (K / N ^ 2 * Charge.axial (state h) s) := by
  have hp := axial_pos hν hh s
  have ht : 0 < clock s h := by unfold clock; positivity
  have he : clock s h ^ 2 = (s:ℝ)^6 * Charge.axial (state h) s := by
    rw [clock,mul_pow,Real.sq_sqrt hp.le,← pow_mul]
  rw [mul_pow,show clock s h ^ 4 = clock s h ^ 2 * clock s h ^ 2 from by ring,
    ← mul_assoc,mul_div_mul_right _ _ (sq_pos_of_pos ht).ne',he]
  ring

theorem scaled_window (hν : IsFreeBoundaryState betaChi ν) (hh : 0 < h)
    (hs : 1 ≤ s) (hN : 0 < N) {D : ℝ}
    (hv : Charge.mass ν s ≤ D * (s:ℝ)^3 * amplitude ν s ^ 2)
    (hq : Fourth hh (box (2*s)) (K * clock s h ^ 4)) :
    sumPairs (state h) (box (2*s)) ≤
      (s:ℝ)^6 * (125 * 1001^2 * D * Charge.axial ν s +
        (250 * (N * Real.sqrt (Charge.axial (state h) s) * harmonic h) +
        K / N^2 * Charge.axial (state h) s) + 125^2 * harmonic h^2) := by
  have hp := axial_pos hν hh s
  have ht : 0 < clock s h := by unfold clock; positivity
  have hu := harmonic_pos hh
  have hm := Charge.mass_pos hν s
  rw [amplitude,Real.sq_sqrt (Charge.axial_nonneg hν _)] at hv
  have h₀ := (pair_upper hν s).trans (mul_le_mul (volume hs)
    (mul_le_mul_of_nonneg_left hv (by norm_num : (0:ℝ) ≤ 1001^2)) (by positivity) (by positivity))
  have h₁ := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (volume hs) (by positivity : 0 ≤ 2 * harmonic h))
    (mul_pos hN ht).le
  have h₂ := mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) (volume hs) 2) (sq_nonneg (harmonic h))
  have hw := window hν hh (mul_pos hN ht) _ hq
  rw [clock_div hν hh hs] at hw
  exact hw.trans ((add_le_add (add_le_add h₀ (add_le_add h₁ le_rfl)) h₂).trans_eq
    (by unfold clock; ring))

theorem axial_bound (hν : IsFreeBoundaryState betaChi ν)
    (hδ : 0 < δ) (hA : 1 ≤ A) :
    ∃ M : ℝ, 0 < M ∧ ∀ s : ℕ, 1 ≤ s → Charge.Regular (Charge.mass ν) δ A s →
      ∀ h : ℝ, ∀ hh : 0 < h, ∀ K : ℝ, 0 < K →
      Fourth hh (box (2*s)) (K * clock s h ^ 4) → ∀ N : ℝ, 0 < N →
      Charge.axial (state h) s ≤ M * (Charge.axial ν s +
        N * Real.sqrt (Charge.axial (state h) s) * harmonic h +
        K / N^2 * Charge.axial (state h) s + harmonic h^2) := by
  obtain ⟨C,hC,hc⟩ := axis_pair
  obtain ⟨D,hD,hd⟩ := charge_volume hν hδ hA
  let M := 1 + C * (125 * 1001^2 * D + 250 + 1 + 125^2)
  have hm : 0 < M := by unfold M; positivity
  refine ⟨M,hm,fun s hs hy h hh K hK hq N hN => ?_⟩
  have hu := harmonic_pos hh
  have hz := axial_pos hν hh s
  have he := (hc h hh s).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (scaled_window hν hh hs hN (hd _ hs hy) hq) hC.le))
  have h₁ : C * (125 * 1001^2 * D) ≤ M := by unfold M; linarith only [hC]
  have h₂ : C * 250 ≤ M := by unfold M; linarith only [hC,mul_pos hC hD]
  have h₃ : C ≤ M := by unfold M; linarith only [hC,mul_pos hC hD]
  have h₄ : 1 + C * 125^2 ≤ M := by unfold M; linarith only [hC,mul_pos hC hD]
  have hl := add_le_add (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_right h₁ (Charge.axial_nonneg hν s))
    (mul_le_mul_of_nonneg_right h₂ (by positivity :
      0 ≤ N * Real.sqrt (Charge.axial (state h) s) * harmonic h)))
    (mul_le_mul_of_nonneg_right h₃ (by positivity : 0 ≤ K/N^2 * Charge.axial (state h) s)))
    (mul_le_mul_of_nonneg_right h₄ (sq_nonneg (harmonic h)))
  apply le_of_mul_le_mul_left _ (show 0 < (s:ℝ)^6 by positivity)
  rw [mul_add M,mul_add M,mul_add M]
  exact he.trans (le_trans (by ring_nf; exact le_rfl) (mul_le_mul_of_nonneg_left hl (by positivity)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Trail
end
