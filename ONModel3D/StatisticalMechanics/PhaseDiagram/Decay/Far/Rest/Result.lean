module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Rest.Reduce

/-! The statement on two far legs from the defects of the translates of one source,
arrival/square.md (2) on a still interval. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far

open Filter Finset MeasureTheory
open Duration (Window windowed two unit)
open Combine (IsShell)
open Chain (sample sample_apply sample_support)
open Ratio (defect)
open Ratio.Far (seed)
open Tensor (point)
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (Space)
open scoped Topology

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)} {β : ℝ}

theorem product_close {V V' I I' W e : ℝ} (hV' : |V'| ≤ 2 * W) (hI : |I| ≤ W)
    (h1 : |V - I| ≤ e) (h2 : |V' - I'| ≤ e) (he : 0 ≤ e) : |V * V' - I * I'| ≤ 3 * W * e := by
  have h3 : V * V' - I * I' = (V - I) * V' + I * (V' - I') := by ring
  rw [h3]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  have h4 := mul_le_mul h1 hV' (abs_nonneg _) he
  have h5 := mul_le_mul hI h2 (abs_nonneg _) ((abs_nonneg _).trans hI)
  linarith

theorem two_leg_of_quiet (hN : 2 ≤ N.val) (h : Threshold.BoundaryState β ν) (hij : i ≠ j)
    (hq : Combine.Quadratic ν) (hQ : Quiet i j ν) : TwoLeg i j ν := by
  intro a b C ha L φ ψ hφ hψ sφ sψ ε hε
  have bound {χ : Space → ℝ} (hχ : Continuous χ) (sχ : tsupport χ ⊆ Metric.ball 0 L) :
      ∃ H : ℝ, ∀ x, |χ x| ≤ H :=
    (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Space) L)
      ((subset_tsupport χ).trans (sχ.trans Metric.ball_subset_closedBall))).exists_bound_of_continuous hχ
  obtain ⟨H₁, hH₁⟩ := bound hφ sφ
  obtain ⟨H₂, hH₂⟩ := bound hψ sψ
  set H := max H₁ H₂
  have hφH (x : Space) : |φ x| ≤ H := (hH₁ x).trans (le_max_left _ _)
  have hψH (x : Space) : |ψ x| ≤ H := (hH₂ x).trans (le_max_right _ _)
  have hH : 0 ≤ H := (abs_nonneg _).trans (hφH 0)
  set W := H * (2 * L + 1) ^ 3 + 1
  have hW : 1 ≤ W := le_add_of_nonneg_left (by positivity)
  set Q := H * (2 * (L + 1 : ℕ) + 1) ^ 3
  have hQ0 : 0 ≤ Q := by positivity
  -- the errors
  set e := min 1 (ε / (6 * W))
  have he : 0 < e := by positivity
  set η := e / (2 * W)
  have hη : 0 < η := by positivity
  obtain ⟨δ, hδ, hshift⟩ := charge_shift (b := b) (Frame.frame hN h hij hq).2.1
    (Growth.axial_pos h hij) ha hη
  obtain ⟨κ, hκ, M₁, m₁, hquiet⟩ := hQ a b C ha (L + 1) (ε / (2 * (4 * Q ^ 2 + 1))) (by positivity)
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp hshift
  have hpow : Tendsto (fun m : ℕ => 2 ^ m) atTop (atTop : Filter ℕ) :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have close {χ : Space → ℝ} (hχ : Continuous χ) (sχ : tsupport χ ⊆ Metric.ball 0 L)
      (hχH : ∀ x, |χ x| ≤ H) : ∀ᶠ m : ℕ in atTop,
        |∑ x ∈ box (L * 2 ^ m), sample (2 ^ m) L χ x - ∫ x, χ x| ≤ e / 2 := by
    have h1 := ((sample_total hχ sχ hχH).comp hpow).eventually
      (Metric.closedBall_mem_nhds _ (half_pos he))
    exact h1.mono fun m hm => by simpa [Real.dist_eq] using hm
  obtain ⟨m₂, hm₂⟩ := eventually_atTop.mp ((close hφ sφ hφH).and (close hψ sψ hψH))
  obtain ⟨M₂, hM₂⟩ := pow_unbounded_of_one_lt (2 * L / δ) (by norm_num : (1:ℝ) < 2)
  refine ⟨κ, hκ, max M₁ M₂, max m₁ (max m₂ n₀), fun m hm n hn hstill w hw => ?_⟩
  have hm1 : m₁ ≤ m := (le_max_left _ _).trans hm
  have hm2 : m₂ ≤ m := ((le_max_left _ _).trans (le_max_right _ _)).trans hm
  have hm3 : n₀ ≤ m := ((le_max_right _ _).trans (le_max_right _ _)).trans hm
  have hn1 : m + M₁ ≤ n := (Nat.add_le_add_left (le_max_left _ _) m).trans hn
  have hn2 : m + M₂ ≤ n := (Nat.add_le_add_left (le_max_right _ _) m).trans hn
  have hdef := hquiet m hm1 n hn1 hstill w hw
  have hR1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  -- the sites of the inner box are small for the outer scale
  have hsmall (x : Site) (hx : x ∈ box (L * 2 ^ m)) : ‖point (2 ^ n) x‖ ≤ δ := by
    refine (norm_point_le (by positivity) hx).trans ?_
    have h1 : (2:ℝ) ^ m * 2 ^ M₂ ≤ 2 ^ n := by
      rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) hn2
    have h2 : 2 * (L:ℝ) ≤ 2 ^ M₂ * δ := ((div_lt_iff₀ hδ).mp hM₂).le
    push_cast
    rw [div_le_iff₀ (by positivity)]
    calc 2 * ((L:ℝ) * 2 ^ m) = 2 * L * 2 ^ m := by ring
      _ ≤ 2 ^ M₂ * δ * 2 ^ m := mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = δ * (2 ^ m * 2 ^ M₂) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 hδ.le
  have hresp (x : Site) (hx : x ∈ box (L * 2 ^ m)) : |two i j ν (unit x) w - 1| ≤ η :=
    shell_response h.stationary hw (hsmall x hx)
      (hn₀ (2 ^ n) (hm3.trans (((Nat.le_add_right _ _).trans hn2).trans Nat.lt_two_pow_self.le)))
  -- the responses of the inner windows
  have key {χ : Space → ℝ} (hχH : ∀ x, |χ x| ≤ H)
      (hc : |∑ x ∈ box (L * 2 ^ m), sample (2 ^ m) L χ x - ∫ x, χ x| ≤ e / 2) :
      |two i j ν (sample (2 ^ m) L χ) w - ∫ x, χ x| ≤ e ∧ |∫ x, χ x| ≤ W ∧
        |two i j ν (sample (2 ^ m) L χ) w| ≤ 2 * W ∧
        defect i j ν (sample (2 ^ m) L χ) w w ≤ ε / 2 := by
    have hw1 := sample_weight hχH hR1 L
    have h1 := sum_response h.stationary (h := w) (fun x hx => (sample_support hx).1) hη.le
      (hw1.trans (le_add_of_nonneg_right zero_le_one)) hresp
    have h2 : η * W = e / 2 := by simp only [η]; field_simp
    rw [h2] at h1
    have h3 := (abs_sum_le_sum_abs _ _).trans hw1
    have h4 := abs_sub_le (two i j ν (sample (2 ^ m) L χ) w)
      (∑ x ∈ box (L * 2 ^ m), sample (2 ^ m) L χ x) (∫ x, χ x)
    have he1 : e ≤ 1 := min_le_left _ _
    have h5 : |∫ x, χ x| ≤ W := by
      have h6 := abs_sub_abs_le_abs_sub (∫ x, χ x) (∑ x ∈ box (L * 2 ^ m), sample (2 ^ m) L χ x)
      rw [abs_sub_comm] at h6
      simp only [W]
      linarith
    refine ⟨by linarith, h5, ?_, ?_⟩
    · have h6 := abs_sub_abs_le_abs_sub (two i j ν (sample (2 ^ m) L χ) w) (∫ x, χ x)
      linarith
    · have h6 := defect_signed h hij hw.nonneg (f := sample (2 ^ m) L χ) (r := 2 ^ m / 1000)
        (A := (L + 1) * 2 ^ m) (L := L * 2 ^ m)
        (by rw [add_mul, one_mul]; exact Nat.add_le_add_left (Nat.div_le_self _ _) _)
        (fun x hx => (sample_support hx).1) (by positivity) (sample_height hχH (2 ^ m) L) hdef
      refine h6.trans ?_
      have h7 : H / ((2 ^ m : ℕ) : ℝ) ^ 3 * (2 * (((L + 1) * 2 ^ m : ℕ) : ℝ) + 1) ^ 3 ≤ Q :=
        scale_volume hH hR1 (L + 1)
      have h8 := pow_le_pow_left₀ (by positivity) h7 2
      calc _ ≤ 4 * Q ^ 2 * (ε / (2 * (4 * Q ^ 2 + 1))) := by gcongr
        _ ≤ ε / 2 := by
          rw [mul_div_assoc', div_le_div_iff₀ (by positivity) two_pos]
          nlinarith [sq_nonneg Q]
  obtain ⟨p1, p2, -, p4⟩ := key hφH (hm₂ m hm2).1
  obtain ⟨q1, -, q3, q4⟩ := key hψH (hm₂ m hm2).2
  have h1 := windowed_pair h hij (sample (2 ^ m) L φ) (sample (2 ^ m) L ψ) hw.nonneg
  have h2 := product_close q3 p2 p1 q1 he.le
  have h3 : √(defect i j ν (sample (2 ^ m) L φ) w w * defect i j ν (sample (2 ^ m) L ψ) w w) ≤ ε / 2 := by
    rw [Real.sqrt_le_left (by positivity), sq]
    refine mul_le_mul p4 q4 ?_ (by positivity)
    rw [defect_swap]
    exact positive h hij w _ hw.nonneg
  have h4 : 3 * W * e ≤ ε / 2 := by
    calc 3 * W * e ≤ 3 * W * (ε / (6 * W)) := mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
      _ = ε / 2 := by field_simp; ring
  have h5 := abs_sub_le (windowed i j ν {sample (2 ^ m) L φ, sample (2 ^ m) L ψ} {w, w} / 2)
    (two i j ν (sample (2 ^ m) L φ) w * two i j ν (sample (2 ^ m) L ψ) w)
    ((∫ x, φ x) * ∫ x, ψ x)
  linarith

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far
end
