module

public import ONModel3D.StatisticalMechanics.Cylinder.Block.Cascade
public import ONModel3D.StatisticalMechanics.Cylinder.Radial.Weighted
import Mathlib.Tactic

/-! Weighted integration at a smoothing scale strictly below the width. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Block

open MeasureTheory Finset Radial.Weight
open Radial (Resistance energy)
open Cylinder.Periodic (T)
open FixedCenter.Large (prismMap)

def factor (r : ℕ) (C : ℝ) := (coefficient r * C)^2

theorem square_bound {X : Type} [Fintype X] {r : ℕ} {l n C J q : ℝ}
    (hl : 1 ≤ l) (hn : 1 ≤ n) (hnl : n ≤ l ^ (37/40:ℝ)) (hC : 0 ≤ C) (hJ : 0 ≤ J)
    (hq : |q| ≤ rate X C J + √n * (reserve r l 1 * rate X C J)) :
    q^2 ≤ factor r C * Fintype.card X * l ^ (19/20:ℝ) * J := by
  have hR := rate_nonneg X hC J
  have h1 : |q| ≤ coefficient r * l ^ (1/80:ℝ) * √n * rate X C J := by
    refine hq.trans ?_
    have ha := le_mul_of_one_le_left hR (Real.one_le_sqrt.mpr hn)
    have hb := mul_le_mul_of_nonneg_right (reserve_first (Nat.cast_nonneg r) hl)
      (mul_nonneg (Real.sqrt_nonneg n) hR)
    linarith only [ha, hb]
  have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
  rw [sq_abs] at h2
  refine h2.trans ?_
  simp only [rate, factor, mul_pow, Real.sq_sqrt (zero_le_one.trans hn),
    Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt hJ]
  have ha := absorb (zero_lt_one.trans_le hl) hnl
  linarith only [mul_le_mul_of_nonneg_left ha
    (by positivity : 0 ≤ (coefficient r)^2 * C^2 * Fintype.card X * J)]

variable {Ω : Type} [MeasurableSpace Ω] [TopologicalSpace Ω] [OpensMeasurableSpace Ω]
  [CompactSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
  {r n : ℕ} [NeZero r] {L : ℕ+} {h β K B : ℝ}
  {m f : Ω → T (r * L.val) L → ℝ}
  {M : Ω → T (r * L.val) L → T (r * L.val) L → ℝ}

theorem weighted
    (hR : Resistance μ β h (prismMap (r * L.val) L.val) m M K) (hK : 0 < K)
    (hB : Fourth μ (prismMap (r * L.val) L.val) L.val n m f B)
    (hn : 0 < n) (hnL : (n:ℝ) ≤ (L.val:ℝ) ^ (37/40:ℝ))
    (hh : 1 ≤ h * Fintype.card (T (r * L.val) L)) (hm : Continuous m)
    (hM : Continuous M) (hf : Continuous f)
    (w : Ω → T (r * L.val) L → ℝ) (hw : Continuous w) :
    (∫ σ, ∑ i, m σ i * f σ i * w σ i ∂μ)^2 ≤
      factor r (max K B) * Fintype.card (T (r*L.val) L) * (L.val:ℝ) ^ (19/20:ℝ) *
      ∫ σ, energy β h (prismMap (r*L.val) L.val) (m σ) (M σ) (w σ) ∂μ := by
  let p := prismMap (r*L.val) L.val
  have he : Continuous (fun σ => energy β h p (m σ) (M σ) (w σ)) := by
    unfold energy
    fun_prop
  obtain ⟨F,hF⟩ := realize hR hK (le_max_left K B) hh hw
    (he.integrable_of_hasCompactSupport (.of_compactSpace _))
  let b := fun σ i => m σ i * f σ i
  have hc : Continuous b := hm.mul hf
  have hlocal := local_le F hw hc
    (fun i => (((continuous_apply i).comp hf).pow 4).integrable_of_hasCompactSupport
      (.of_compactSpace _)) (fun i => (hB.1 i).trans (le_max_right K B)) hF
  let q := ∫ σ, ∑ i, m σ i * f σ i * w σ i ∂μ
  have hq := abs_add_le (q - F.pair b 0) (F.pair b 0)
  rw [sub_add_cancel] at hq
  refine square_bound (by exact_mod_cast L.pos) (by exact_mod_cast hn) hnL F.pos.le F.nonneg ?_
  exact hq.trans (add_le_add hlocal (hB.pair_le F hn hc (le_max_right K B)))

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Block
end
