module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Estimate.Weight

/-! Explicit spacing factors for the translated pairs and for high rows on ordinary cells. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Estimate

open Finset

open MeasureTheory Position Sampling
open QFTInfra.LatticeMaximalCorrelation (Normal IsReflectionPositiveState)
variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {B f n g W R k K : ℕ} {A : Layout B f} {ε b : ℝ} {r : Fin n → Fin B}
  {D : Finset (Tag f n)} {ξ : Tag f n → Site}
  {F : Finset (Fin f)} {S : Finset (Fin n)} {c : Fin 3}
  {l d J o m u q : ℕ} {s η P C L X Y : ℝ}

theorem pair_ratio (h : A.Good g W R k K ε b) (hw : 1 ≤ W) (hu : 1 ≤ u)
    (hy : 0 < Y) (hY : Y ≤ 24*u) (t : Fin B) :
    Source.gain * (8*A.w t*K:ℕ) / (gap W u:ℝ) ≤ Source.gain * (8*K:ℕ) * 24 * Y⁻¹ := by
  have hg : 0 < (gap W u:ℝ) := by unfold gap; positivity
  have hm : 0 ≤ Source.gain := by unfold Source.gain; positivity
  rw [← div_eq_mul_inv,div_le_div_iff₀ hg hy]
  have he : (8*A.w t*K:ℕ) ≤ 8*W*K := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
    (h.layers.depth _).2)
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (Nat.cast_le.2 he) hm)
    hY hy.le (by positivity)).trans_eq ?_
  unfold gap
  push_cast
  ring

theorem Budget.pair (hp : Budget K o k b P) (h : A.Good g W R k K ε b)
    (hw : 1 ≤ W) (hu : 1 ≤ u) (hy : 0 < Y) (hY : Y ≤ 24*u)
    (r : Fin n → Fin B) (t : Fin n) :
    pairCost A K o (gap W u) b r t ≤ P * (Y⁻¹)^o := by
  have hb := h.shift.one_le
  have hm := Insert.mass_ge K o
  have hg : 0 ≤ Source.gain := by unfold Source.gain; positivity
  rw [pairCost]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (by positivity) (pair_ratio h hw hu hy hY (r t)) _) (by positivity)) (by positivity)).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hp.coarse (by positivity))
  rw [mul_pow _ (Y⁻¹)]
  ring

variable {t : Fin f}

theorem single_ratio (hs : Rough.Scales g W R s) (h : A.Good g W R k K ε b)
    (he : 0 ≤ ε) (ho : t ∉ A.T) (ht : A.c t ≠ 1) :
    Source.gain * A.c t / A.w (A.l t) ≤ Source.gain * b * ((R/W:ℝ)^ε)⁻¹ := by
  have hb := h.shift.one_le
  have hg : 0 ≤ Source.gain := by unfold Source.gain; positivity
  have hw : 0 < (A.w (A.l t):ℝ) := by exact_mod_cast hs.g_one.trans (h.layers.depth _).1
  have hx := zero_lt_one.trans_le hs.ratio
  have ha : 1 < (A.c t:ℝ) := by
    exact_mod_cast lt_of_le_of_ne (h.row t).side (Ne.symm ht)
  have hc := (Nat.cast_le.2 (h.ordinary t ho).2.1).trans (h.layers.side_small _)
  have hc' := (le_max_iff.1 hc).resolve_left (not_le.2 ha)
  have hr : (R/W:ℝ) ≤ R/A.w (A.l t) :=
    div_le_div_of_nonneg_left (by positivity) hw (Nat.cast_le.2 (h.layers.depth _).2)
  have hd := Real.rpow_le_rpow_of_nonpos hx hr (neg_nonpos.2 he)
  rw [Real.rpow_neg hx.le] at hd
  rw [div_le_iff₀ hw]
  exact (mul_le_mul_of_nonneg_left (hc'.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hd hw.le) (by positivity))) hg).trans_eq (by ring)

theorem single_size (hs : Rough.Scales g W R s) (h : A.Good g W R k K ε b)
    (he : 0 ≤ ε) (ho : t ∉ A.T) (ht : A.c t ≠ 1)
    (hx : Source.gain * b ≤ (R/W:ℝ)^ε) :
    Source.gain * A.c t ≤ (A.w (A.l t):ℝ) := by
  have hw : 0 < (A.w (A.l t):ℝ) := by exact_mod_cast hs.g_one.trans (h.layers.depth _).1
  have h₁ := single_ratio hs h he ho ht
  rw [← div_eq_mul_inv] at h₁
  exact (div_le_iff₀ hw).1 (h₁.trans (div_le_one_of_le₀ hx (by positivity)) : _ ≤ (1:ℝ))
    |>.trans_eq (one_mul _)

theorem Budget.single (hp : Budget K o k b P)
    (hs : Rough.Scales g W R s) (h : A.Good g W R k K ε b)
    (he : 0 ≤ ε) (ho : t ∉ A.T) (ht : A.c t ≠ 1) :
    singleCost A k b t ≤ P * (((R/W:ℝ)^ε)⁻¹)^k := by
  have hb := h.shift.one_le
  have hg : 0 ≤ Source.gain := by unfold Source.gain; positivity
  rw [singleCost]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (single_ratio hs h he ho ht) _) (by positivity)).trans ?_
  rw [mul_pow, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hp.fine (by positivity)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Estimate
end
