module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Jump.Collect
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Jump.Clock
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Jump.Normalize

/-! The single-root step on a finite graph. Beyond the local
entrance tests, only an upper bound for the total ordinary loss
is used. The alternative with small hit probability is settled
directly by the field damage cutoff. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Jump

open MeasureTheory Scaling.Thermal Scaling.Thermal.Length
open Scaling.Thermal.Length.Weak (ghost level target reach)
open Scaling.Thermal.Length.Weak.Choose (income usage limit penalty width overhead)
open Scaling.Thermal.Length.Weak.Lower (allowance allowance_pos cutoff cutoff_pos)
open NonGaussian.Bridge (response response_nonneg)
open NonGaussian (betaChi)
open StatisticalMechanics.PhaseDiagram.Pressure (box_card)
open scoped ENNReal

variable {β c d ξ H K h f : ℝ} {s t n L : ℕ}

def ceiling (c d ξ H K : ℝ) (L s t : ℕ) :=
  max (2 / allowance c * ((s:ℝ)/t)^6)
    (discount c d ξ H L * ((s:ℝ)/t)^(-(1/6):ℝ) * K)

theorem toll_nonneg (hs : 1 ≤ s) (β c : ℝ) (L t : ℕ) : 0 ≤ toll β c L s t := by
  have h₀ := price_pos (c := c) (zero_lt_one.trans_le (factor_ge L))
  have h₁ := normal_pos hs t
  unfold toll
  positivity

private theorem small {P Y : ℝ} (ht : 1 ≤ t) (hs : 1 ≤ s) (hc : 0 < c)
    (hy : 0 ≤ Y) (hf : 0 ≤ f)
    (hp : cutoff c β s t * P ≤ 2 * (f * Y)) :
    P * level β s^2 ≤ ceiling c d ξ H K L s t * Y * f := by
  have h₁ : 0 < (t:ℝ) := Nat.cast_pos.mpr ht
  have h₂ : 0 < (s:ℝ) := Nat.cast_pos.mpr hs
  have h₃ := allowance_pos hc
  have h₄ := mul_le_mul_of_nonneg_left hp
    (show 0 ≤ ((s:ℝ)/t)^6 / allowance c by positivity)
  unfold cutoff at h₄
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_left _ _) hy) hf)
  exact le_trans (le_of_eq (by field_simp)) (h₄.trans_eq (by field_simp))

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
    (G : NonGaussian.Bridge.Graph I E) (S : Finset I) (hh : 0 ≤ h)
    (P : Site → I) (p : I → Site) (a : I) (q : Option I → ℝ)

def Total (β c : ℝ) (s t n L : ℕ) : Prop :=
  outlay G S hh P p a q s t n L (observed G S hh P q s) (threshold β c s t) ≤
    ENNReal.ofReal (toll β c L s t) *
      ENNReal.ofReal (∑ v ∈ box (3*s), response G (q ∘ some) a (P v))

theorem step (hβ : β ∈ Set.Ioc 0 betaChi) (ht : 1 ≤ t) (hs : 6*t ≤ s)
    (hL : 6 ≤ L) (hl : L*t ≤ s) (hw : width L * t ≤ s)
    (hn : 1 ≤ n) (hn' : n*(8*t) ≤ s) (hn'' : s ≤ n*(16*t))
    (hc : 0 < c) (hd : 0 < d) (hH : 0 < H) (hK : 0 ≤ K)
    (hξ : 0 < ξ) (hu : ξ * (127:ℝ)^3 ≤ c/8)
    (hy : 2 * ((L:ℝ)+3)^2 * Critical.slidingConstant * X β t ≤ c/8 * X β s)
    (hq : 0 ≤ q) (hv : 0 < q none) (hv' : q none ≤ 1)
    (hf : 0 < f) (hf' : f ≤ level β t * Real.sqrt (q none))
    (ha : p a ∉ box (3*s))
    (hedge : ∀ i j, G.jump i j ≠ 0 → p j ∈ box (2*s) → ‖p i - p j‖ = 1)
    (hcap : ∀ i ∈ box (3*s), response (ghost G S hh) q (some (P i)) none ≤ f)
    (h : Tested G S hh P p q β c d ξ H K f s t L
      (observed G S hh P q s) (threshold β c s t))
    (hz : Total G S hh P p a q β c s t n L) :
    (reach (ghost G S hh) q (some a) none (target p 0 s)).toReal * level β s^2 ≤
      ceiling c d ξ H K L s t * mean G (q ∘ some) P (box (3*s)) a * f := by
  have hs' : 1 ≤ s := by omega
  have hL' : 1 ≤ L := by omega
  have h₀ : 0 < ((box (3*s)).card:ℝ) := by rw [box_card]; positivity
  have hY : 0 ≤ ∑ v ∈ box (3*s), response G (q ∘ some) a (P v) :=
    Finset.sum_nonneg fun _ _ => response_nonneg ..
  by_cases hp : 2 * (f * mean G (q ∘ some) P (box (3*s)) a) ≤
      cutoff c β s t * (reach (ghost G S hh) q (some a) none (target p 0 s)).toReal
  · have hP := Weak.Loss.retained G S hh hq a (B := target p 0 s) (fun h => h)
      (box (3*s)) P h₀ (cutoff_pos hc hβ hs' ht) hcap hp
    have hR := Weak.Choose.expense (hh := hh) G S p a hq hs' hn hL' t (box (3*s)) P
    have hD : Continuous (observed G S hh P q s) := Weak.Loss.damage_continuous ..
    have hD' : Antitone (observed G S hh P q s) := Weak.Loss.damage_anti ..
    unfold Total at hz
    obtain ⟨hI,hJ⟩ := collected G S hh P p a q hβ ht hs hL hl hc hd hH hξ hu hy hq hv hv'
      hf hf' ha hD.measurable h (ne_top_of_le_ne_top
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) hR)
        (ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) hz)
    have hA : p a ∉ box (2*s) := fun h' => ha (Critical.Cut.box_subset (by omega) h')
    have hM := Weak.Choose.supply (S := S) (hh := hh) hq hs' ht hn hL' hw hn' hA hedge
      hD.measurable hD' (threshold β c s t)
    have hB := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hI) hM
    have hU := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) hR
    have hV := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) hz
    have h₁ : 0 ≤ penalty L := by unfold penalty; positivity
    have h₂ := (Weak.Choose.limit_pos hs' hn t).le
    have h₃ : 0 ≤ overhead s t n L := by unfold overhead; positivity
    rw [ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal h₂,
      ENNReal.toReal_ofReal h₁] at hB
    rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal h₃,ENNReal.toReal_ofReal hY] at hU
    rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (toll_nonneg hs' β c L t),
      ENNReal.toReal_ofReal hY] at hV
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (div_nonneg hY h₀.le)) hf.le)
    exact normalized hβ ht (by omega) hn'' hn' hc hd hξ hH hK hf.le hY
      ENNReal.toReal_nonneg ENNReal.toReal_nonneg hP hB hU hV hJ
  exact small ht hs' hc (div_nonneg hY h₀.le) hf.le (le_of_not_ge hp)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Jump
end
