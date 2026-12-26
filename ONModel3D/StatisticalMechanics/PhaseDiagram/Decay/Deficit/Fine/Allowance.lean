module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine.Price
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cumulant.Model.Sum

/-! Charge each unfinished difference to the error at the current layer.
The terminal layer has the same scale exponent as an ordinary cumulant. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine

open Finset MeasureTheory Cumulant Cumulant.Model

variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Param} {τ : ι → ℕ} {a g : ι → ℝ}
  {c Z₀ : ℝ} {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)} {i j : Fin N}
  {x z : ι → Site} {E : Set Site} {Z : SpinConfiguration N → ℝ}
  {hm : ∀ v, MeasurePreserving (Model.move v) ν.toMeasure ν.toMeasure}

/-- Use the larger moment order for errors and the true number of labels at the end. -/
def allowance (P : Param) (m : ℕ) (B : ℝ) (t : ℕ) : ℝ :=
  (16 * P.M * P.Λ ^ 3 * P.β) ^ m * B *
    (P.L / P.M ^ t) ^ (P.ρ * ((if t < P.J then P.d else m : ℕ):ℝ))

theorem allowance_nonneg (hP : P.Fits) {B : ℝ} (hB : 0 ≤ B) (m t : ℕ) :
    0 ≤ allowance P m B t := by
  have := hP.β
  have := hP.L
  have := hP.one
  unfold allowance
  positivity

theorem Price.weight (h : Price P τ a g c) (hP : P.Fits) (hρ : 1 ≤ P.ρ)
    (hJ : (P.M:ℝ) ^ P.J ≤ P.L) (hd : 26 * Fintype.card ι ≤ P.d)
    {D : Finset (Finset (Option ι))} (hD : Family D) {t : ℕ} {s : State ι}
    (hs : Reach (frame P x ∅) 0 P.J (initial D) t s) (ht : t ≤ P.J)
    (hw : cost P.M P.L P.ρ P.ε P.J t s ≤ Z₀) :
    2 ^ #(pending τ t) * (budget τ a (P.Λ ^ Fintype.card ι) t *
      (scene P i j ν hm x z E Z).base.weight s) ≤
        allowance P (Fintype.card ι) ((2*c) ^ Fintype.card ι * (∏ i, g i) * Z₀) t := by
  have hΛ := hP.one
  have hM := hP.M_pos
  have hβ := hP.β
  have hL := hP.L
  have hc := h.one
  have hz : 0 ≤ Z₀ := le_trans (by unfold cost; positivity) hw
  have hg : 0 ≤ ∏ i, g i := prod_nonneg fun i _ => h.gain i
  have h1 := weight_le (i := i) (j := j) hP hJ hm x ∅ Z hD hs hw
  have h2 := h.budget_le hP hJ ht
  have h3 := combine_ratio hP hρ hJ hd ht
  have h4 : 0 ≤ (scene P i j ν hm x z E Z).base.weight s := by
    change 0 ≤ (tower P i j ν hm x ∅ Z).weight s
    unfold Tower.weight
    refine mul_nonneg (prod_nonneg fun l _ => pow_nonneg ?_ _) (prod_nonneg fun k _ =>
      (hP.size_pos (s.time k)).le)
    change 0 ≤ 16 * P.cut l * P.Λ ^ 2
    have := hM.le.trans (hP.cut_ge l)
    positivity
  rw [← mul_assoc]
  refine (mul_le_mul h2 h1 h4 (by positivity)).trans ?_
  unfold allowance
  rw [show (16 * (P.M:ℝ) * P.Λ ^ 3 * P.β) =
    P.Λ * (16 * (P.M:ℝ) * P.Λ ^ 2 * P.β) by ring, mul_pow P.Λ]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h3 (by positivity))
  ring

/-- The layer errors still sum to at most the terminal allowance. -/
theorem allowance_sum (hP : P.Fits) (hS : P.Small) (hJ : (P.M:ℝ) ^ P.J ≤ P.L)
    {B : ℝ} (hB : 0 ≤ B) (m : ℕ) :
    allowance P m B P.J +
        ∑ t ∈ Ico 0 P.J, 2 * P.d * (fault P (t+1) * allowance P m B t) ≤
      2 * ((16 * P.M * P.Λ ^ 3 * P.β) ^ m * B * (P.L / P.M ^ P.J) ^ (P.ρ * m)) := by
  set b := (16 * (P.M:ℝ) * P.Λ ^ 3 * P.β) ^ m * B
  have hb : 0 ≤ b := by have := hP.one; have := hP.β; unfold b; positivity
  have e : (∑ t ∈ Ico 0 P.J, 2 * P.d * (fault P (t+1) * allowance P m B t)) =
      b * ∑ t ∈ Ico 0 P.J, 2 * P.d *
        (fault P (t+1) * (P.L / P.M ^ t) ^ (P.ρ * P.d)) := by
    rw [mul_sum]
    refine sum_congr rfl fun t ht => ?_
    rw [allowance, ite_eq_left (mem_Ico.mp ht).2]
    unfold b
    ring
  have h1 := (fault_sum hP hS hJ (m := P.d) le_rfl).trans
    (Real.one_le_rpow (ratio_ge hP hJ le_rfl) (mul_nonneg hP.ρ (Nat.cast_nonneg m)))
  rw [e, allowance, ite_eq_right (lt_irrefl _), two_mul (b * _)]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left h1 hb)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine
end
