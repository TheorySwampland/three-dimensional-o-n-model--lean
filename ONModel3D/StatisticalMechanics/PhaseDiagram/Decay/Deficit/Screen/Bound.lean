module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Screen.Cell
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Screen.Parameter

/-! Numerical bounds for the coarse coordinates: the number of the coordinates, the product of
the two scales of a layer, and the clock. See non-gaussianity/positive/coarse.md, section 与对称重排配合. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Screen

open Finset Report

theorem thick_side {R : ℕ} {A ε x width side : ℝ} (hR : 1 ≤ R) (hε : 0 ≤ ε)
    (hw : x ^ (-A) ≤ width) (hw' : width ≤ 1) (hs : 1/R ≤ side ∧ width ^ (1+ε) ≤ side) :
    x ^ (-A) ≤ thick R width ∧ thick R width ≤ 1 ∧ thick R width ^ (1+ε) ≤ side := by
  have hR1 : (1:ℝ) ≤ R := by exact_mod_cast hR
  have h1 : 1 / (R:ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; exact hR1
  refine ⟨hw.trans (le_max_left _ _), max_le hw' h1, ?_⟩
  rcases max_choice width (1/(R:ℝ)) with h | h
  · rw [thick, h]
    exact hs.2
  · rw [thick, h]
    refine le_trans ?_ hs.1
    simpa using Real.rpow_le_rpow_of_exponent_ge (by positivity) h1 (by linarith : 1 ≤ 1 + ε)

/-- The product of the scales of the cells and of the layer. -/
theorem scale_product {A ε η W σ x : ℝ} (hA : 1 ≤ A) (hx : 1 ≤ x) (hε : 0 ≤ ε) (hη : 0 ≤ η)
    (hsmall : A * (4 * η + 2 * ε + 2 * ε * η) ≤ 2/1000) (hσ : 0 < σ)
    (hW : x ^ (-A) ≤ W) (hσW : W ^ (1+ε) ≤ σ) :
    √(σ ^ (1 - 2 * η)) * √(W * σ ^ (-(3:ℝ)) * A * W ^ (1 - 2 * η)) ≤ A * x ^ (1/1000 : ℝ) := by
  have hx0 : 0 < x := by linarith
  have hW0 : 0 < W := (Real.rpow_pos_of_pos hx0 _).trans_le hW
  rw [← Real.sqrt_mul (Real.rpow_nonneg hσ.le _)]
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  set e := 4 * η + 2 * ε + 2 * ε * η with he
  have he0 : 0 ≤ e := by positivity
  have h1 : σ ^ (1 - 2 * η) * (W * σ ^ (-(3:ℝ)) * A * W ^ (1 - 2 * η)) =
      A * (W ^ (2 - 2 * η) * σ ^ (-(2 + 2 * η))) := by
    have e1 : W ^ (2 - 2 * η) = W * W ^ (1 - 2 * η) := by
      rw [show 2 - 2 * η = 1 + (1 - 2 * η) by ring, Real.rpow_add hW0, Real.rpow_one]
    have e2 : σ ^ (-(2 + 2 * η)) = σ ^ (1 - 2 * η) * σ ^ (-(3:ℝ)) := by
      rw [← Real.rpow_add hσ]
      congr 1
      ring
    rw [e1, e2]
    ring
  have h2 : σ ^ (-(2 + 2 * η)) ≤ W ^ ((1+ε) * -(2 + 2 * η)) := by
    rw [Real.rpow_mul hW0.le]
    exact Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hW0 _) hσW (by linarith)
  have h3 : W ^ (2 - 2 * η) * W ^ ((1+ε) * -(2 + 2 * η)) = W ^ (-e) := by
    rw [← Real.rpow_add hW0]
    congr 1
    rw [he]
    ring
  have h4 : W ^ (-e) ≤ x ^ (2/1000 : ℝ) := by
    refine (Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hx0 _) hW (by linarith)).trans ?_
    rw [← Real.rpow_mul hx0.le]
    exact Real.rpow_le_rpow_of_exponent_le hx (by linarith)
  have h5 : (A * x ^ (1/1000 : ℝ)) ^ 2 = A * (A * x ^ (2/1000 : ℝ)) := by
    rw [mul_pow, ← Real.rpow_natCast (x ^ (1/1000 : ℝ)), ← Real.rpow_mul hx0.le]
    norm_num
    ring
  rw [h1, h5]
  refine mul_le_mul_of_nonneg_left ?_ (by linarith)
  refine (mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg hW0.le _)).trans ?_
  rw [h3]
  refine h4.trans (le_mul_of_one_le_left (Real.rpow_nonneg hx0.le _) hA)

/-- The number of the coarse coordinates. -/
theorem coarse_card {S : Finset Site} {R k B : ℕ} {A ε : ℝ} {I : Type} [Fintype I]
    {vec : I → ↥S → ℝ} {layer : I → Fin B} {width side : Fin B → ℝ} (hk : 1 ≤ k) (hA : 1 ≤ A)
    (hε : 0 ≤ ε) (hε' : ε ≤ 1) (hc : Coarse S R k A ε B I vec layer width side)
    (hB : (B:ℝ) ≤ A * Real.log k) :
    (Fintype.card I : ℝ) ≤ A * Real.log k * (A * (k:ℝ) ^ (6 * A)) := by
  have hk1 : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0:ℝ) < k := by linarith
  have h1 (l : Fin B) : (Fintype.card {a // layer a = l} : ℝ) ≤ A * (k:ℝ) ^ (6 * A) := by
    have hw0 : 0 < width l := (Real.rpow_pos_of_pos hk0 _).trans_le (hc.width_ge l)
    have h2 : (k:ℝ) ^ (-(2 * A)) ≤ side l := by
      refine le_trans ?_ (hc.side_ge l).2
      refine le_trans ?_ (Real.rpow_le_rpow (Real.rpow_nonneg hk0.le _) (hc.width_ge l)
        (by linarith : 0 ≤ 1 + ε))
      rw [← Real.rpow_mul hk0.le]
      exact Real.rpow_le_rpow_of_exponent_le hk1 (by nlinarith)
    have h3 : side l ^ (-(3:ℝ)) ≤ (k:ℝ) ^ (6 * A) := by
      refine (Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hk0 _) h2 (by norm_num)).trans_eq ?_
      rw [← Real.rpow_mul hk0.le]
      congr 1
      ring
    rw [Fintype.card_subtype]
    refine (hc.count l).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    exact (mul_le_of_le_one_left (Real.rpow_nonneg ((Real.rpow_nonneg hk0.le _).trans h2) _)
      (hc.width_le l)).trans h3
  have h4 := sum_layer layer fun _ => (1:ℝ)
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h4
  rw [h4]
  refine (Finset.sum_le_sum fun l _ => h1 l).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hB (by positivity)

/-- The exponent of the tail along the segment. -/
theorem clock_level {A Ce Cs Cc : ℝ} {k n : ℕ} (h : Choice A Ce Cs Cc k) (hCe : 0 < Ce)
    (hCs : 0 < Cs) (hCc : 0 < Cc) (hn : (n:ℝ) ≤ 2 * level k) (hn₁ : 1 ≤ n) :
    level k ≤ (k:ℝ) ^ (-(4 * A)) / (Ce * √(Cc * (k:ℝ) ^ (-(8 * A + 2)) *
      (12 * Cs ^ 2 * n ^ 2))) := by
  have hk0 : (0:ℝ) < k := by linarith [h.one]
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn₁
  have hl : 0 < level k := Real.rpow_pos_of_pos hk0 _
  have hp := Real.rpow_pos_of_pos hk0 (-(8 * A + 2))
  rw [le_div_iff₀ (by positivity)]
  have h1 : √(Cc * (k:ℝ) ^ (-(8 * A + 2)) * (12 * Cs ^ 2 * n ^ 2)) ≤
      √(Cc * 48 * Cs ^ 2) * ((k:ℝ) ^ (-(4 * A + 1)) * level k) := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    have h2 : ((k:ℝ) ^ (-(4 * A + 1))) ^ 2 = (k:ℝ) ^ (-(8 * A + 2)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hk0.le]
      congr 1
      push_cast
      ring
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), h2]
    have h3 : (n:ℝ) ^ 2 ≤ (2 * level k) ^ 2 := pow_le_pow_left₀ hn0.le hn 2
    have h4 := mul_le_mul_of_nonneg_left h3
      (by positivity : 0 ≤ Cc * (k:ℝ) ^ (-(8 * A + 2)) * (12 * Cs ^ 2))
    linarith
  have h5 : (k:ℝ) ^ (-(4 * A)) = (k:ℝ) ^ (-(4 * A + 1)) * k := by
    nth_rewrite 3 [← Real.rpow_one (k:ℝ)]
    rw [← Real.rpow_add hk0]
    congr 1
    ring
  rw [h5]
  have h6 := mul_le_mul_of_nonneg_left h.clock (Real.rpow_nonneg hk0.le (-(4 * A + 1)))
  have h7 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ level k * Ce)
  linarith

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Screen
end
