module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Close.Load

/-! The moment of the clock centred at the terminal vertex is the sum over the cells of joint readings with frozen marks, up to a multiple of one joint reading. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Close

open MeasureTheory
open Bridge Threshold
open Bridge.Prediction (region mem_region)
open State (Arrival Window place plateau)
open Long.Cone.Flow (reading)
open Height.Wave (Space)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : Arrival} {M v n : ℕ}
  {f g w N φ : Space → ℝ} {T : Finset Space} {χ : Space → Space → ℝ} {κ : ℝ}
  {b : ↥S.box} {r : ↥S.box → ℝ}

theorem Cells.centre (hc : Cells f w g N n κ T χ) (hw : Continuous w) (b : Space) :
    Window (centred g w b) 7 :=
  ⟨continuous_const.mul (hw.comp (continuous_id.sub continuous_const)),fun x => (hc.below b x).1,
    fun x hx => le_antisymm ((hc.below b x).2.trans_eq (hc.major.outside x hx)) (hc.below b x).1⟩

/-- The comparison for fixed terminal radii. -/
theorem Cells.at_state (hc : Cells f w g N n κ T χ) (hw : Window w 2) (h : S.Ready M v)
    (hν : IsFreeBoundaryState betaChi ν) (hM : 7 ≤ M) (hκ : 0 ≤ κ) (hr : r ≤ 1)
    (b : ↥S.box) :
    |∑ c ∈ T, χ c (place v S.o b.val) * load S ν v (centred g w c) r ^ (n+1) -
      f (place v S.o b.val) * S.clock ν v w b r ^ (n+1)| ≤
        κ * (n+1) * (plateau 6 (place v S.o b.val) * load S ν v N r ^ (n+1)) := by
  let β := place v S.o b.val
  let X := load S ν v N r
  let A := load S ν v (centred g w β) r
  have hβ := hc.centre hw.continuous β
  have hX : 0 ≤ X := Ready.load_nonneg h hν hM hc.major hr
  have hA : f β * S.clock ν v w b r ^ (n+1) = A^(n+1) := by
    rw [← (hc.root β).2,← mul_pow]
    exact congrArg (·^(n+1)) (Ready.load_centred h hM hβ).symm
  have hs : A^(n+1) = ∑ c ∈ T, χ c β * A^(n+1) := by
    rw [← Finset.sum_mul]
    by_cases hz : g β = 0
    · have h₀ : A = 0 := by
        rw [show A = g β * S.clock ν v w b r from Ready.load_centred h hM hβ,hz,zero_mul]
      rw [h₀,zero_pow n.succ_ne_zero,mul_zero]
    · rw [hc.sum β hz,one_mul]
  change |∑ c ∈ T, χ c β * load S ν v (centred g w c) r ^ (n+1) - f β * _| ≤
    κ * (n+1) * (plateau 6 β * X^(n+1))
  rw [hA,hs,← Finset.sum_sub_distrib]
  have ht (c : Space) (hT : c ∈ T) :
      |χ c β * load S ν v (centred g w c) r ^ (n+1) - χ c β * A^(n+1)| ≤
        χ c β * (κ * (n+1) * X^(n+1)) := by
    have hp := (hc.part c hT).nonneg β
    rw [← mul_sub,abs_mul,abs_of_nonneg hp]
    by_cases hz : χ c β = 0
    · rw [hz,zero_mul,zero_mul]
    refine mul_le_mul_of_nonneg_left ?_ hp
    have hcw := hc.mark c hT
    have hd : |load S ν v (centred g w c) r - A| ≤ κ * X := Ready.load_close h hν hM hcw hβ hc.major hr
      fun x => by rw [abs_sub_comm]; exact hc.close c hT β hz x
    have h₁ := Ready.load_nonneg h hν hM hcw hr
    have h₂ := Ready.load_nonneg h hν hM hβ hr
    have h₃ := Ready.load_mono h hν hM hcw hc.major hr fun x => (hc.below c x).2
    have h₄ := Ready.load_mono h hν hM hβ hc.major hr fun x => (hc.below β x).2
    have hm : max |load S ν v (centred g w c) r| |A| ≤ X :=
      max_le (by rwa [abs_of_nonneg h₁]) (by rwa [abs_of_nonneg h₂])
    refine (abs_pow_sub_pow_le _ _ _).trans ?_
    rw [Nat.add_sub_cancel]
    refine (mul_le_mul (mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg _))
      (pow_le_pow_left₀ ((abs_nonneg _).trans (le_max_left _ _)) hm n) (by positivity)
      (mul_nonneg ((abs_nonneg _).trans hd) (Nat.cast_nonneg _))).trans_eq ?_
    push_cast
    ring
  have hk : 0 ≤ κ * (n+1) * X^(n+1) := by positivity
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum ht).trans ?_)
  rw [← Finset.sum_mul]
  exact (mul_le_mul_of_nonneg_right (hc.total β) hk).trans_eq (by ring)

theorem Ready.load_integrable (h : S.Ready M v) (hν : IsFreeBoundaryState betaChi ν) (hM : 7 ≤ M)
    (hφ : Window φ 7) (j : ℕ) (b : ↥S.box) :
    Integrable (fun t : History ↥S.box => load S ν v φ (t 0) ^ j)
      (Marked.law S.graph S.q S.a b) := by
  have hf := Marked.law_finite S.graph S.a b h.intact.nonneg
  have hm : Measurable fun t : History ↥S.box => load S ν v φ (t 0) := by
    unfold load
    fun_prop
  refine Integrable.of_bound (hm.pow_const j).aestronglyMeasurable (load S ν v φ 0 ^ j)
    ((h.bound b).mono fun t ht => ?_)
  have h₀ := Ready.load_nonneg h hν hM hφ ht.2
  rw [Real.norm_of_nonneg (pow_nonneg h₀ j)]
  refine pow_le_pow_left₀ h₀ (div_le_div_of_nonneg_right (Finset.sum_le_sum fun y _ =>
    mul_le_mul_of_nonneg_left ?_ (hφ.nonneg _)) (unitTime_pos hν v).le) j
  exact sub_le_sub_left (ht.1 y) _

/-- The comparison of the normalized readings. -/
theorem Cells.moment (hc : Cells f w g N n κ T χ) (hw : Window w 2) (h : S.Ready M v)
    (hν : IsFreeBoundaryState betaChi ν) (hM : 7 ≤ M) (hκ : 0 ≤ κ) :
    |∑ c ∈ T, reading S ν v (List.replicate (n+1) (centred g w c)) (χ c) -
      S.moment ν v f w (n+1)| ≤
        κ * (n+1) * reading S ν v (List.replicate (n+1) N) (plateau 6) := by
  have hp := h.row_pos
  let L (b : ↥S.box) := Marked.law S.graph S.q S.a b
  have hi (c : Space) (hT : c ∈ T) (b : ↥S.box) := Ready.load_integrable h hν hM (hc.mark c hT) (n+1) b
  have hj (b : ↥S.box) := Ready.load_integrable h hν hM hc.major (n+1) b
  have hk (b : ↥S.box) := h.integrable_clock hν hw.nonneg (continuous_pow (n+1)) b
  let D (b : ↥S.box) (t : History ↥S.box) : ℝ :=
    ∑ c ∈ T, χ c (place v S.o b.val) * load S ν v (centred g w c) (t 0) ^ (n+1) -
      f (place v S.o b.val) * S.clock ν v w b (t 0) ^ (n+1)
  have hs (b : ↥S.box) : Integrable (fun t : History ↥S.box => ∑ c ∈ T,
      χ c (place v S.o b.val) * load S ν v (centred g w c) (t 0) ^ (n+1)) (L b) :=
    integrable_finsetSum _ fun c hT => (hi c hT b).const_mul _
  have hD (b : ↥S.box) : (∫ t, D b t ∂L b) =
      (∑ c ∈ T, χ c (place v S.o b.val) * ∫ t, load S ν v (centred g w c) (t 0) ^ (n+1) ∂L b) -
        f (place v S.o b.val) * ∫ t, S.clock ν v w b (t 0) ^ (n+1) ∂L b := by
    rw [integral_sub (hs b) ((hk b).const_mul _),integral_const_mul,
      integral_finsetSum _ fun c hT => (hi c hT b).const_mul _]
    simp_rw [integral_const_mul]
    rfl
  have he : ∑ c ∈ T, reading S ν v (List.replicate (n+1) (centred g w c)) (χ c) -
      S.moment ν v f w (n+1) = (∑ b, ∫ t, D b t ∂L b) / S.row v := by
    simp only [reading,clocks_replicate,Arrival.moment]
    rw [← Finset.sum_div,Finset.sum_comm,← sub_div,← Finset.sum_sub_distrib]
    exact congrArg (· / _) (Finset.sum_congr rfl fun b _ => (hD b).symm)
  rw [he,abs_div,abs_of_pos hp]
  simp only [reading,clocks_replicate]
  rw [← mul_div_assoc,Finset.mul_sum]
  refine div_le_div_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun b _ => ?_)) hp.le
  rw [← integral_const_mul,← integral_const_mul]
  refine (abs_integral_le_integral_abs).trans (integral_mono_ae ?_ ?_ ?_)
  · exact ((hs b).sub ((hk b).const_mul _)).abs
  · exact ((hj b).const_mul _).const_mul _
  · filter_upwards [h.bound b] with t ht
    exact hc.at_state hw h hν hM hκ ht.2 b

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Close
end
