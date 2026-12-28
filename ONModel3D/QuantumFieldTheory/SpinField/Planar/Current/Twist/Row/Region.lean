module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Region.Record

/-! Periodic consequences of the finite-graph comparison.
The cost of a very large record excludes a two-label estimate
at any admissible earlier radius within its sixth-power budget. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Region

open Filter MeasureTheory NonGaussian Threshold StatisticalMechanics PhaseDiagram
open PhaseDiagram.Threshold (Side)
open Scaling.Thermal Scaling.Thermal.Length
open Critical (slidingConstant)
open Weak (level)
open Weak.Lower (portion allowance)
open Weak.Choose (width)
open Jump (discount ceiling portionInner portionInner_pos)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {l L B t s : ℕ} {δ ξ H c : ℝ}

theorem Record.blocks (hs : Record l s δ) (hδ : 0 ≤ δ)
    (ht : 1 ≤ t) (hL : 6 ≤ L) (hl : 4 ≤ l) (hl' : l < L)
    (hw : width L * t ≤ s) (hB : 6 ≤ B)
    (hC : 54 * slidingConstant * Weak.Lower.expense ≤ B) (hb : B*t ≤ s)
    (hi : Remote.Inner betaChi c t) (hc : 0 < c)
    (he : 12 * Critical.Drop.axial (XY.freeState betaChi) (L*t) ≤ c/2 * level betaChi t^2)
    (hH : 0 < H) (hξ : 0 < ξ) (hu : ξ * (127:ℝ)^3 ≤ portion B/8)
    (hy : separated B L s t)
    (hsmall : 2 / allowance (portion B) * ((s:ℝ)/t)^6 < price l s)
    (hfar : 2 * discount (portion B) (Remote.factor c) ξ H L < ((s:ℝ)/t)^(1/6:ℝ)) :
    ∃ᶠ P : Side in atTop, ¬ Labels P ξ H s t l L B := by
  have h₀ : 1 ≤ l := by omega
  have h₁ := price_ge h₀ t
  have hp : 0 < (t:ℝ) := Nat.cast_pos.mpr ht
  have hq : 0 < (s:ℝ) := Nat.cast_pos.mpr hs.pos
  have hts : t ≤ s := (Nat.le_mul_of_pos_left _ (by omega : 0 < B)).trans hb
  have ht' : price l t ≤ price l s := (hs.before t ht hts).trans
    (mul_le_of_le_one_left (zero_le_one.trans hs.high.le)
      (Real.rpow_le_one (by positivity) ((div_le_one hq).mpr (Nat.cast_le.mpr hts)) hδ))
  apply not_eventually.mp
  intro h
  have hf : ∀ᶠ P : Side in atTop,
      Uniform P (ceiling (portion B) (Remote.factor c) ξ H (2*price l t) L s t) l s := by
    filter_upwards [twice h₀ t,eventual_full s,h,Susceptibility.Kernel.tendsto_side.eventually
      (eventually_gt_atTop (2*(4*s)))] with P htest hr hlabels hP
    exact jump ht hL hl hl' hw hB hC hb hi hc he hH (by positivity) hξ hu hy hP hr hlabels htest
  refine (price_le hf).not_gt (max_lt hs.high (max_lt hsmall ?_))
  rw [Real.rpow_neg (by positivity)]
  refine lt_of_lt_of_le ?_ ht'
  have h₃ := (div_lt_one (Real.rpow_pos_of_pos (div_pos hq hp) _)).mpr hfar
  refine lt_of_eq_of_lt ?_ (mul_lt_of_lt_one_left (zero_lt_one.trans_le h₁) h₃)
  ring

theorem estimate (hν : IsFreeBoundaryState betaChi ν) (hl : 4 ≤ l)
    (h : ∀ B : ℕ, 6 ≤ B → 54 * Critical.slidingConstant * Weak.Lower.expense ≤ B →
      ∃ᶠ L : ℕ in atTop, ∃ ξ H : ℝ, 0 < ξ ∧ 0 < H ∧ ξ * (127:ℝ)^3 ≤ portion B/8 ∧
        LabelBound ξ H l L B) :
    RowEstimate ν := by
  obtain ⟨B,hB,hC⟩ := Weak.Lower.exists_ratio
  obtain ⟨L₀,h₀,he⟩ := Remote.enlargement portionInner_pos
  obtain ⟨L,⟨ξ,H,hξ,hH,hu,ha⟩,hL,hl'⟩ := ((h B hB hC).and_eventually
    ((eventually_ge_atTop L₀).and (eventually_gt_atTop l))).exists
  let b : Band := ⟨betaChi,half_le_self betaChi_pos.le,le_rfl⟩
  exact ha.estimate hν hl hl' (h₀.trans hL) hB hC (he L hL b) hH hξ hu

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Region
