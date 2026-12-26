module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Parameter

/-! The numerical conditions of Screen.engine for a translated box, following the
choice from Screen/Result. The layer count and the cell multiplicity are kept separate
from the width exponent. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal

open MeasureTheory Finset Screen Report

variable {S : Finset Site} {I : Type} [Fintype I] {r R B : ℕ}
  {A d ε η Ce Cs Cc : ℝ} {vec : I → ↥S → ℝ} {layer : I → Fin B} {width side : Fin B → ℝ}

theorem scale_budget (hA : 1 ≤ A) (hd : A ≤ d) (hε : 0 < ε) (hη : 0 < η) (hη' : η ≤ ε)
    (hAε : A * ε = 1/4000) (hR : 1 ≤ R) (hc : Coarse S R r d ε B I vec layer width side)
    (hw : ∀ l, (r:ℝ)^(-A) ≤ width l)
    (hCe : 0 < Ce) (hCs : 0 < Cs) (hch : Choice A Ce (Cs*d) Cc r) (l : Fin B) :
    Ce * (Cs * √(side l ^ (1 - 2 * η))) * (Cs * d * √(thick R (width l) *
      side l ^ (-(3:ℝ)) * d * thick R (width l) ^ (1 - 2 * η))) * level r ^ (5/2 : ℝ) *
        √(2 * ((4 * r : ℕ) : ℝ)) ≤ (r:ℝ) ^ (0.51 : ℝ) := by
  have hr := hch.one
  have h₀ := zero_lt_one.trans_le hr
  have hd₀ := zero_lt_one.trans_le (hA.trans hd)
  have hσ : 0 < side l :=
    (by have : (0:ℝ) < R := Nat.cast_pos.mpr hR; positivity : 0 < 1/(R:ℝ)).trans_le (hc.side_ge l).1
  obtain ⟨t₁,_,t₃⟩ := thick_side hR hε.le (hw l) (hc.width_le l) (hc.side_ge l)
  have hAη : A * η ≤ 1/4000 := (mul_le_mul_of_nonneg_left hη' (by linarith : 0 ≤ A)).trans_eq hAε
  have hAη₀ : 0 ≤ A * η := by positivity
  have hε' : ε ≤ 1/4000 := by nlinarith
  have t₄ := wide_scale hA hd hr hε.le hη.le (by nlinarith) hσ t₁ t₃
  have hu : 0 ≤ level r := by unfold level; positivity
  refine le_trans ?_ hch.scale
  rw [show √(2 * ((4 * r : ℕ) : ℝ)) = √(8 * r) by congr 1; push_cast; ring]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_
    (Real.rpow_nonneg hu _)) (Real.sqrt_nonneg _)
  have t₅ := mul_le_mul_of_nonneg_left t₄ (by positivity : 0 ≤ Ce * (Cs ^ 2 * d))
  refine le_trans (le_of_eq ?_) (t₅.trans ?_)
  · ring
  refine (le_mul_of_one_le_left (by positivity) hA).trans_eq ?_
  ring

theorem layer_budget (hB : (B:ℝ) ≤ (r:ℝ)^(1/200:ℝ)) :
    (B:ℝ)^2 * (r:ℝ)^(0.51:ℝ) ≤ ((r:ℝ)^(0.26:ℝ))^2 := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · norm_num
  have hr' := Nat.cast_pos (α := ℝ) |>.mpr hr
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hB 2)
    (Real.rpow_nonneg hr'.le (0.51:ℝ))).trans_eq ?_
  rw [← Real.rpow_mul_natCast hr'.le,← Real.rpow_add hr',← Real.rpow_mul_natCast hr'.le]
  norm_num

/-- A polynomial number of coordinates fits both thresholds of the engine. -/
theorem size_budget (hA : 1 ≤ A) (hch : Choice A Ce Cs Cc r)
    (hI : (Fintype.card I:ℝ) ≤ (r:ℝ)^(7*A)) :
    (Fintype.card I:ℝ) * ((r:ℝ)^(-(4*A)))^2 ≤ 1 ∧
    (Fintype.card I:ℝ) * (12 * Cs^2 * (⌈level r⌉₊:ℝ)^2) ≤ (r:ℝ)^(8*A) := by
  have hr := hch.one
  have hr' := zero_lt_one.trans_le hr
  constructor
  · refine (mul_le_mul_of_nonneg_right hI (by positivity :
      0 ≤ ((r:ℝ)^(-(4*A)))^2)).trans ?_
    rw [← Real.rpow_mul_natCast hr'.le,← Real.rpow_add hr']
    refine Real.rpow_le_one_of_one_le_of_nonpos hr ?_
    push_cast
    linarith
  · have h : 1 ≤ level r := Real.one_le_rpow hr (by norm_num)
    have he : (⌈level r⌉₊:ℝ) ≤ 2 * level r := by
      linarith [Nat.ceil_lt_add_one (zero_le_one.trans h)]
    refine (mul_le_mul hI ?_ (by positivity) (by positivity)).trans hch.size
    gcongr

def tolerance (Ce A : ℝ) (r : ℕ) : ℝ :=
  10 * Ce * (r:ℝ)^(7*A) * Real.exp (-level r)

/-- Combined loss of the layer and clock tests. -/
theorem loss_budget (hA : 1 ≤ A) (hCe : 1 ≤ Ce) (hCs : 0 < Cs) (hCc : 0 < Cc)
    (hch : Choice A Ce Cs Cc r) (hI : (Fintype.card I:ℝ) ≤ (r:ℝ)^(7*A))
    (hB : (B:ℝ) ≤ (r:ℝ)^(1/200:ℝ)) :
    Ce * (Fintype.card I + B) * Real.exp (-level r) ≤ tolerance Ce A r ∧
    Fintype.card I * (8 * Real.exp (-(⌈level r⌉₊:ℝ)) + Ce * Real.exp (-((r:ℝ)^(-(4*A)) /
      (Ce * √(Cc * (r:ℝ)^(-(8*A+2)) * (12*Cs^2*(⌈level r⌉₊:ℝ)^2)))))) ≤ tolerance Ce A r := by
  have hr := hch.one
  have hr' := zero_lt_one.trans_le hr
  have hu : 1 ≤ level r := Real.one_le_rpow hr (by norm_num)
  have hn : 1 ≤ ⌈level r⌉₊ := Nat.one_le_ceil_iff.mpr (by linarith)
  have hn' : (⌈level r⌉₊:ℝ) ≤ 2 * level r := by
    linarith [Nat.ceil_lt_add_one (zero_le_one.trans hu)]
  have hCe₀ := zero_lt_one.trans_le hCe
  constructor
  · have hB' := hB.trans (Real.rpow_le_rpow_of_exponent_le hr (by linarith : (1:ℝ)/200 ≤ 7*A))
    have he : (Fintype.card I:ℝ) + B ≤ 10*(r:ℝ)^(7*A) := by
      linarith [show 0 < (r:ℝ)^(7*A) by positivity]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he hCe₀.le)
      (Real.exp_pos (-level r)).le).trans_eq (by unfold tolerance; ring)
  have h₁ := clock_level hch hCe₀ hCs hCc hn' hn
  have h₂ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg h₁)) hCe₀.le
  have h₃ := Real.exp_le_exp.mpr (neg_le_neg (Nat.le_ceil (level r)))
  have h₄ := le_mul_of_one_le_left (Real.exp_pos (-level r)).le hCe
  rw [tolerance,mul_right_comm _ ((r:ℝ)^(7*A)),mul_comm _ ((r:ℝ)^(7*A))]
  exact mul_le_mul hI (by linarith [Real.exp_pos (-level r)]) (by positivity) (by positivity)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal
end
