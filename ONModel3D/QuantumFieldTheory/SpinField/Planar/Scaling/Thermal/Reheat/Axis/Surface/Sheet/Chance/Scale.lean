module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Sheet.Chance.Event
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Balancing the two event estimates gives one exponent above
zero for every cube up to the inverse mass. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Sheet

open Filter MeasureTheory Finset StatisticalMechanics
open NonGaussian (betaChi boxSum)
open Equator Equator.Window
open Equator.Window.Ramp (Gap Ready ball ratio choose_ratio)
open Equator.Window.Ramp.Budget.Plan.Scale (State)
open Equator.Prior.Sheet (Thin window window_core gap_window cube_mono blank Tame)
open Detect (Coupling Row)
open Detect.Window.Ramp.Shell (Origin)
open Detect.Window.Ramp.Budget.Centered (increment)

/-- The gain in probability for one cube. -/
def order (o : Origin) : ℝ := o.d.α / (96 * o.d.p)

theorem order_pos (o : Origin) : 0 < order o := by
  have h : 0 < (o.d.p:ℝ) := by exact_mod_cast (show 0 < o.d.p by have := o.d.degree; omega)
  exact div_pos o.d.pos (by positivity)

theorem order_le (o : Origin) : order o ≤ 1/4 := by
  have h : (2:ℝ) ≤ (o.d.p:ℝ) := by exact_mod_cast o.d.degree
  rw [order,div_le_iff₀ (by positivity)]
  linarith [o.d.small]

theorem chance (htw : Current.BoundedTwist) (o : Origin) (Q : ℝ) (hQ : 0 ≤ Q) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (β : ℝ) (ν : State) [Coupling β], Row β ν → ∀ {R : ℕ} {c : Site} {Λ J P T : Finset Site}
      (σ : SpinConfiguration 2), (R:ℝ) * Thermal.m β ≤ 1 → 0 < R →
      move c (box (20*R)) ⊆ Λ → J ⊆ window c R → Thin J Q → P ⊆ move c (box R) →
      T ⊆ window c R → Disjoint T (move c (box (2*R))) → Disjoint P J →
      Tame (Window.Ramp.White.law (volumeLaw β Λ 0 σ) (boxSum ν R))
        (increment β (volumeLaw β Λ 0 σ) (boxSum ν R) (window c R) J P T blank)
        C (order o) := by
  obtain ⟨Z,K,hZ,hK,h⟩ := chance_large htw o Q hQ
  let p : ℝ := o.d.p
  have hp : 2 ≤ p := (by exact_mod_cast o.d.degree : (2:ℝ) ≤ (o.d.p:ℝ))
  let τ := 1/(48*p)
  have hτ : 0 < τ := by positivity
  have hτ' : τ ≤ 1/96 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hτp : τ * (12*p) = 1/4 := by unfold τ; field_simp; norm_num
  have hδ : τ * (o.d.α/2) = order o := by unfold τ order p; ring
  have hδ₁ := order_pos o
  have hδ₂ := order_le o
  let B := 1500 * |betaChi| + 12
  have hB : 0 ≤ B := by positivity
  have hZ0 : 0 < Z := by linarith
  refine ⟨K*(Z+1) + B*(2*Z)^(12*o.d.p),by positivity,?_⟩
  intro β ν _ hrow R c Λ J P T σ hmass hR hΛ hJ hT hP hT' hd hPJ
  let μ := volumeLaw β Λ 0 σ
  let law := Window.Ramp.White.law μ (boxSum ν R)
  have hPT : Disjoint P T := (hd.mono_right (hP.trans (cube_mono (by omega)))).symm
  have hν := ((window_region β hR hΛ σ) _ (Subset.refl _)).window
  have hi : Integrable (increment β μ (boxSum ν R) (window c R) J P T blank) law := by
    have := (negative (X := boxSum ν R) (Y := blank) hν hJ
      (hP.trans (cube_mono (by omega))) hT' (empty_subset _) hPT).finite.neg
    simpa only [Pi.neg_def,neg_neg] using this
  refine ⟨hi,fun e _ => ?_⟩
  rcases (measureReal_nonneg (μ := law) (s := e)).eq_or_lt with h₀|h₀
  · have hz := (measureReal_eq_zero_iff (measure_ne_top law e)).mp h₀.symm
    rw [Measure.restrict_eq_zero.mpr hz,integral_zero_measure]
    positivity
  let a := law.real e
  have ha : a ≤ 1 := measureReal_le_one
  let N := Z * a^(-τ)
  have haτ : 1 ≤ a^(-τ) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos h₀ ha (by linarith)
  have hN : Z ≤ N := le_mul_of_one_le_right hZ0.le haτ
  have hs : √a = a^(1/2:ℝ) := Real.sqrt_eq_rpow a
  have hpow (x : ℝ) (hx : order o ≤ x) : a^x ≤ a^(order o) :=
    Real.rpow_le_rpow_of_exponent_ge h₀ ha hx
  have hn : 0 ≤ a^(order o) := Real.rpow_nonneg h₀.le _
  have hsplit : (K*(Z+1) + B*(2*Z)^(12*o.d.p)) * a^(order o) =
      K*(Z+1)*a^(order o) + B*(2*Z)^(12*o.d.p)*a^(order o) := by ring
  change _ ≤ (K*(Z+1) + B*(2*Z)^(12*o.d.p)) * a^(order o)
  rw [hsplit]
  have hr₁ : 0 ≤ K*(Z+1)*a^(order o) := by positivity
  have hr₂ : 0 ≤ B*(2*Z)^(12*o.d.p)*a^(order o) := by positivity
  rcases le_or_gt ((2*N)^(4*o.d.p)) (R:ℝ) with hc|hc
  · refine (h β ν hrow σ hmass hR hΛ hJ hT hP hT' hd hN hc e).trans (le_trans ?_ (le_add_of_nonneg_right hr₂))
    have h₁ : N * √a ≤ Z * a^(order o) := by
      unfold N
      rw [hs,mul_assoc,← Real.rpow_add h₀]
      exact mul_le_mul_of_nonneg_left (hpow _ (by linarith)) hZ0.le
    have h₂ : N^(-(o.d.α/2)) ≤ a^(order o) := by
      have hα := o.d.pos
      unfold N
      rw [Real.mul_rpow hZ0.le (by positivity),← Real.rpow_mul h₀.le,
        show -τ * -(o.d.α/2) = order o by rw [neg_mul_neg,hδ]]
      exact mul_le_of_le_one_left hn (Real.rpow_le_one_of_one_le_of_nonpos hZ (by linarith))
    change K * (N * √a + N^(-(o.d.α/2))) ≤ _
    calc
      _ ≤ K * (Z * a^(order o) + a^(order o)) :=
        mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) hK
      _ = _ := by ring
  refine (chance_small (β := β) σ hR hΛ hJ hP hT' (disjoint_union_right.mpr ⟨hPJ,hPT⟩) e).trans
    (le_trans ?_ (le_add_of_nonneg_left hr₁))
  change B * (R:ℝ)^3 * √a ≤ _
  have h₁ : (R:ℝ)^3 ≤ (2*N)^(12*o.d.p) := by
    refine (pow_le_pow_left₀ (Nat.cast_nonneg R) hc.le 3).trans_eq ?_
    rw [← pow_mul]
    congr 1
    ring
  have h₂ : (2*N)^(12*o.d.p) * √a = (2*Z)^(12*o.d.p) * a^(1/4:ℝ) := by
    have he : (2*N)^(12*o.d.p) = (2*Z)^(12*o.d.p) * a^(-(1/4:ℝ)) := by
      unfold N
      rw [← mul_assoc,mul_pow,← Real.rpow_mul_natCast h₀.le]
      congr 2
      push_cast
      change -τ * (12*p) = _
      linarith
    rw [he,hs,mul_assoc,← Real.rpow_add h₀,show (-(1/4:ℝ)+1/2) = 1/4 by norm_num]
  calc
    _ ≤ B * (2*N)^(12*o.d.p) * √a := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h₁ hB) (Real.sqrt_nonneg _)
    _ = B * (2*Z)^(12*o.d.p) * a^(1/4:ℝ) := by rw [mul_assoc,h₂]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hpow _ hδ₂) (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Sheet
end
