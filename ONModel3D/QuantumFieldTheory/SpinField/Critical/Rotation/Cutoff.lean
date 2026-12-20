module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation.Window

/-! From a single-radius estimate for the two central insertions to
the exponential type bound (12) for the angular profile. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation

open NonzeroQFT Filter
open scoped Topology

/-- Formula (11) at a single radius. The estimate for the error is needed
only for real angles, irrespective of the imaginary height of the rectangle. -/
structure CutoffBound (p : ℝ → ℂ) (w b B M A c R : ℝ) (f : ℂ → ℂ) : Prop where
  diff : ∀ z ∈ pane w b, DifferentiableAt ℂ f z
  size : ∀ z ∈ pane w b, ‖f z‖ ≤ M^2 * R^2
  real : ∀ x : ℝ, |x| < w → ‖f x - p x‖ ≤ A * B *
    Real.exp (-c * Real.exp (R^2 / (16*B)))

/-- All constants except the variance scale B are fixed before choosing
the height. In particular the tail threshold is uniform in the spacing. -/
def HasCutoffs (p : ℝ → ℂ) : Prop :=
  ∃ w t₀ C M A q₀ c : ℝ, 0 < w ∧ 0 < t₀ ∧ 0 ≤ C ∧ 1 ≤ M ∧ 0 < c ∧
    ∀ b : ℝ, 0 < b → ∃ B : ℝ, 0 < B ∧
      B ≤ C * (1 + (t₀ * Real.exp (-(b+1)))⁻¹ ^ 3) ∧
      ∀ R : ℝ, 0 < R → q₀ ≤ R^2/B → ∃ f, CutoffBound p w b B M A c R f

variable {p : ℝ → ℂ} {w b B M A c : ℝ}

theorem CutoffBound.dyadic {q : ℝ} {u : ℕ → ℂ → ℂ} (hB : 0 < B) (hM : 1 ≤ M)
    (hc : 0 < c) (hq : A ≤ q)
    (h : ∀ j, CutoffBound p w b B M A c (angularCutoffRadius q c B j) (u j)) :
    WindowCutoff p w b (6*M^2*(angularCutoffRatio q c * B)) u := by
  let K := M^2*(angularCutoffRatio q c * B)
  have hrat := angularCutoffRatio_one_le q c
  have hpos : 0 < angularCutoffRatio q c := zero_lt_one.trans_le hrat
  have hK : 0 ≤ K := by unfold K; positivity
  have hAB : A * B ≤ K :=
    (mul_le_mul_of_nonneg_right ((hq.trans (le_max_right 1 q)).trans (le_max_left _ _))
      hB.le).trans (le_mul_of_one_le_left (mul_pos hpos hB).le (one_le_pow₀ hM))
  have hs (j : ℕ) (z : ℂ) (hz : z ∈ pane w b) : ‖u j z‖ ≤ K * 4^j := by
    apply ((h j).size z hz).trans_eq
    rw [angularCutoffRadius_sq q c hB.le]
    unfold K
    ring
  have he (j : ℕ) (x : ℝ) (hx : |x| < w) :
      ‖u j x - p x‖ ≤ K * Real.exp (-Real.exp (4^j)) :=
    ((h j).real x hx).trans (mul_le_mul hAB (angularCutoffRadius_tail q hc hB j)
      (Real.exp_nonneg _) hK)
  rw [mul_assoc 6]
  change WindowCutoff p w b (6*K) u
  refine ⟨by positivity,fun j => (h j).diff,?_,?_,?_,?_⟩
  · intro z hz
    exact (hs 0 z hz).trans (by rw [pow_zero,mul_one]; linarith)
  · intro j z hz
    apply (norm_sub_le _ _).trans
    apply (add_le_add (hs (j+1) z hz) (hs j z hz)).trans
    rw [pow_succ]
    nlinarith [mul_nonneg hK (show 0 ≤ (4:ℝ)^j by positivity)]
  · intro j x hx
    rw [← sub_sub_sub_cancel_right _ _ (p x)]
    apply (norm_sub_le _ _).trans
    apply (add_le_add (he (j+1) x hx) (he j x hx)).trans
    have hex : Real.exp (-Real.exp (4^(j+1))) ≤ Real.exp (-Real.exp (4^j)) := by
      rw [Real.exp_le_exp,neg_le_neg_iff,Real.exp_le_exp]
      exact pow_le_pow_right₀ (by norm_num) (Nat.le_succ _)
    apply (add_le_add_left (mul_le_mul_of_nonneg_left hex hK) _).trans
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right
      (by nlinarith [le_mul_of_one_le_right hK (one_le_pow₀ (show (1:ℝ) ≤ 4 by norm_num)
        (n := j))]) (Real.exp_nonneg _)
  · intro x hx
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    apply squeeze_zero (fun _ => norm_nonneg _) (fun j => he j x hx)
    have ht := Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (Real.tendsto_exp_atTop.comp (tendsto_pow_atTop_atTop_of_one_lt
        (show (1:ℝ) < 4 by norm_num)))
    simpa only [Function.comp_apply,mul_zero] using ht.const_mul K

theorem HasCutoffs.strip (h : HasCutoffs p) : StripAt p 0 := by
  obtain ⟨w,t₀,C,M,A,q₀,c,hw,ht₀,hC,hM,hc,h⟩ := h
  let q := max q₀ A
  apply WindowCutoff.strip (q₀ := q) (c := c) (M := M) hw hC ht₀
  intro b hb
  obtain ⟨B,hB,hsize,hfamily⟩ := h b hb
  choose u hu using fun j =>
    hfamily (angularCutoffRadius q c B j)
      ((Real.sqrt_pos.mpr hB).trans_le (angularCutoffRadius_ge_sqrt q c hB.le j))
      ((le_max_left q₀ A).trans (angularCutoffRadius_ratio_ge q c hB j))
  exact ⟨B,u,hB.le,hsize,CutoffBound.dyadic hB hM hc (le_max_right _ _) hu⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation
end
