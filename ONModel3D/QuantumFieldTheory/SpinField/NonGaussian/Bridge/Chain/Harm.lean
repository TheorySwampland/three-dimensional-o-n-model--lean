module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Pairs

/-! The damage of one chain, of one mark and of two chains on one residual graph, in the unit of the window variance. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain

open MeasureTheory
open scoped ENNReal
open Sector Projection
variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
    (g : Graph I E) {q r : I → ℝ} {a : I}
    {D Y : Finset I} {m t e C : ℝ} {n k : ℕ} {P : List I → Prop}

/-- The loss of the two chain mass is divided by the variance of the full window. -/
def harm (D Y : Finset I) (m : ℝ) (p : I → ℝ) :=
  damage g D Y m p + (family g (flat D) 2 1 - family g (flat D) 2 p)/mag g 1 D

theorem continuous_harm (D Y : Finset I) (m : ℝ) : Continuous (harm g D Y m) :=
  (continuous_damage g D Y m).add
    ((continuous_const.sub (continuous_family g (flat D) 2)).div_const _)

theorem damage_le_harm (hQ : q ≤ 1) (D Y : Finset I) (m : ℝ) :
    damage g D Y m q ≤ harm g D Y m q :=
  le_add_of_nonneg_right (div_nonneg (sub_nonneg.mpr (family_mono g (flat_nonneg D) 2 hQ))
    (mag_nonneg g 1 D))

theorem harm_nonneg (hq : 0 ≤ q) (hQ : q ≤ 1) (hm : 0 < m) (D Y : Finset I) :
    0 ≤ harm g D Y m q := (damage_nonneg g hq hQ hm D Y).trans (damage_le_harm g hQ D Y m)

theorem harm_anti (hr : 0 ≤ r) (h : r ≤ q) (hm : 0 < m) (D Y : Finset I) :
    harm g D Y m q ≤ harm g D Y m r :=
  add_le_add (damage_anti g hr h hm D Y) (div_le_div_of_nonneg_right
    (sub_le_sub_left (family_mono g (flat_nonneg D) 2 h) _) (mag_nonneg g 1 D))

theorem outer_add (hq : 0 ≤ q) (a : I) (D : Finset I) {F H : (I → ℝ) → ℝ} (hF : Continuous F)
    (hH : Continuous H) : outer g q a D (fun r => F r + H r) = outer g q a D F + outer g q a D H := by
  simp only [outer,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun b _ =>
    integral_add (integrable_end g hq a b hF) (integrable_end g hq a b hH)

theorem outer_const (hq : 0 ≤ q) (a : I) (D : Finset I) (c : ℝ) :
    outer g q a D (fun _ => c) = row g q a D * c := by
  simp only [outer,row,Finset.sum_mul]
  exact Finset.sum_congr rfl fun b _ => see_const g hq ..

theorem outer_div (a : I) (D : Finset I) (F : (I → ℝ) → ℝ) (c : ℝ) :
    outer g q a D (fun r => F r / c) = outer g q a D F / c := by
  simp only [outer,Finset.sum_div]
  exact Finset.sum_congr rfl fun b _ => integral_div ..

variable {g}

theorem Protected.pairs (h : Protected g q D P e n) (a : I) :
    (n:ℝ) * outer g q a D (fun r => (family g (flat D) 2 1 - family g (flat D) 2 r)/mag g 1 D) ≤
      50 * mag g 1 D * row g q a D := by
  have hm := h.mass
  have hr := row_nonneg g q a D
  have hc := continuous_family g (flat D) 2
  have hs : (fun r => family g (flat D) 2 1 - family g (flat D) 2 r) = fun r =>
      (family g (flat D) 2 1 - family g (flat D) 2 q) +
        (family g (flat D) 2 q - family g (flat D) 2 r) := by funext r; ring
  have hl := family_loss g (flat_nonneg D) h.nonneg h.upper h.confined h.kept h.cost 1
  rw [flat_weight,variance_flat] at hl
  norm_num at hl
  have hw := weak_pair_flat g h.nonneg a D
  have ho := h.ordinary a
  have hn : 0 ≤ outer g q a D (fun r => mag g q D - mag g r D) := by
    refine Finset.sum_nonneg fun b _ => integral_nonneg_of_ae ?_
    exact (Marked.law_bound g a b h.nonneg).mono fun t ht => sub_nonneg.mpr (mag_mono g ht.2 D)
  have hq : Continuous fun r => family g (flat D) 2 q - family g (flat D) 2 r := continuous_const.sub hc
  rw [outer_div,hs,outer_add g h.nonneg a D
    (F := fun _ => family g (flat D) 2 1 - family g (flat D) 2 q)
    (H := fun r => family g (flat D) 2 q - family g (flat D) 2 r) continuous_const hq,
    outer_const g h.nonneg,← mul_div_assoc,div_le_iff₀ hm,mul_add]
  have h₁ : (n:ℝ) * (row g q a D * (family g (flat D) 2 1 - family g (flat D) 2 q)) ≤
      2 * mag g 1 D * mag g 1 D * row g q a D := by
    have hd := mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.mpr hl) (Nat.cast_nonneg (α := ℝ) n)
    have hp := mul_le_mul_of_nonneg_left h.price (show 0 ≤ 2 * mag g 1 D by positivity)
    have := mul_le_mul_of_nonneg_right (hd.trans (by linarith only [hp] :
      (n:ℝ) * (2 * mag g 1 D * ((D.card:ℝ)^2 * e)) ≤ 2 * mag g 1 D * mag g 1 D)) hr
    linarith only [this]
  have h₂ : (n:ℝ) * outer g q a D (fun r => family g (flat D) 2 q - family g (flat D) 2 r) ≤
      48 * mag g 1 D * mag g 1 D * row g q a D := by
    have hp := mul_le_mul_of_nonneg_left (hw.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (mag_mono g h.upper D) zero_le_two) hn)) (Nat.cast_nonneg (α := ℝ) n)
    have := mul_le_mul_of_nonneg_left ho (show 0 ≤ 2 * mag g 1 D by positivity)
    linarith only [hp,this]
  linarith only [h₁,h₂]

theorem Protected.harmed (h : Protected g q D P e n) (hY : Y ⊆ D)
    (hm : 0 < m) (ht : 1 ≤ t) (hk : (n:ℝ) ≤ t^(k+1)) (hC : 0 ≤ C)
    (hu : timeMoment g 1 D Y m (k+1) ≤ C * mag g 1 D)
    (hv : timeMoment g q D Y m (k+1) ≤ C * mag g q D) (a : I) :
    (n:ℝ) * outer g q a D (harm g D Y m) ≤
      (100+2*C) * t * mag g 1 D * row g q a D := by
  have he : harm g D Y m = fun r => damage g D Y m r +
      (family g (flat D) 2 1 - family g (flat D) 2 r)/mag g 1 D := rfl
  have hc : Continuous fun r => (family g (flat D) 2 1 - family g (flat D) 2 r)/mag g 1 D :=
    (continuous_const.sub (continuous_family g (flat D) 2)).div_const _
  rw [he,outer_add g h.nonneg a D (F := damage g D Y m)
    (H := fun r => (family g (flat D) 2 1 - family g (flat D) 2 r)/mag g 1 D)
    (continuous_damage g D Y m) hc,mul_add]
  have hp := h.pairs a
  have := le_mul_of_one_le_left (mul_nonneg h.mass.le (row_nonneg g q a D)) ht
  linarith only [h.after hY hm ht hk hC hu hv a,hp,this]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain
end
