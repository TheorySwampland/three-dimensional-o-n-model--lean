module

public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A punctured cubic volume bound controls a truncated inverse
power below exponent three. Removing the center lets the same
dyadic estimate apply to discrete sampling. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Packing

open MeasureTheory Function
open scoped ENNReal

variable {X : Type} [MeasurableSpace X] {μ : Measure X}
    {δ : X → X → ℝ} {s r K : ℝ}

def Cubic (μ : Measure X) (δ : X → X → ℝ) (K : ℝ) : Prop :=
  ∀ y t, 0 < t → μ {x | 0 < δ x y ∧ δ x y ≤ t} ≤ ENNReal.ofReal (K * t^3)

def contact (δ : X → X → ℝ) (s r : ℝ) (x y : X) : ℝ :=
  if 0 < δ x y ∧ δ x y ≤ r then (r / δ x y)^s else 0

omit [MeasurableSpace X] in
theorem contact_nonneg (hr : 0 < r) (s : ℝ) (x y : X) : 0 ≤ contact δ s r x y := by
  unfold contact
  split
  · rename_i h
    exact Real.rpow_nonneg (div_nonneg hr.le h.1.le) _
  · exact le_rfl

theorem measurable_contact (hm : Measurable (uncurry δ)) (hs : 0 ≤ s) (r : ℝ) :
    Measurable (uncurry (contact δ s r)) := by
  exact Measurable.ite ((measurableSet_lt measurable_const hm).inter
    (measurableSet_le hm measurable_const))
    ((Real.continuous_rpow_const hs).measurable.comp (measurable_const.div hm)) measurable_const

def price (K s : ℝ) := K * 2^s * (1 - 2^s/8)⁻¹

private theorem ratio_lt (hs : s < 3) : (2:ℝ)^s / 8 < 1 := by
  have h := Real.rpow_lt_rpow_of_exponent_lt one_lt_two hs
  norm_num at h
  linarith

theorem price_nonneg (hK : 0 ≤ K) (hs : s < 3) : 0 ≤ price K s :=
  mul_nonneg (by positivity) (inv_nonneg.mpr (sub_nonneg.mpr (ratio_lt hs).le))

private theorem series (hK : 0 ≤ K) (hs : s < 3) (hr : 0 < r) :
    (∑' n : ℕ, ENNReal.ofReal (((2:ℝ)^s)^(n+1) * (K * (r / 2^n)^3))) =
      ENNReal.ofReal (price K s * r^3) := by
  have he (n : ℕ) : ((2:ℝ)^s)^(n+1) * (K * (r / 2^n)^3) =
      K * 2^s * r^3 * ((2:ℝ)^s/8)^n := by
    have h : ((2:ℝ)^n)^3 = (8:ℝ)^n := by rw [← pow_mul,Nat.mul_comm,pow_mul]; norm_num
    rw [div_pow,h,div_pow,pow_succ]
    ring
  simp_rw [he]
  have ht := summable_geometric_of_lt_one (by positivity) (ratio_lt hs)
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) (ht.mul_left _),
    tsum_mul_left,tsum_geometric_of_lt_one (by positivity) (ratio_lt hs),price]
  congr 1
  ring

theorem Cubic.integral (h : Cubic μ δ K) (hm : Measurable (uncurry δ))
    (hK : 0 ≤ K) (hs : 0 ≤ s) (hu : s < 3) (hr : 0 < r) (y : X) :
    (∫⁻ x, ENNReal.ofReal (contact δ s r x y) ∂μ) ≤ ENNReal.ofReal (price K s * r^3) := by
  let S (n : ℕ) := {x | 0 < δ x y ∧ δ x y ≤ r / 2^n}
  let a (n : ℕ) := ((2:ℝ)^s)^(n+1)
  let g (n : ℕ) := (S n).indicator (fun _ => ENNReal.ofReal (a n))
  have hd : Measurable fun x => δ x y :=
    hm.comp (f := fun x => (x,y)) (measurable_id.prodMk measurable_const)
  have hS (n) : MeasurableSet (S n) := (measurableSet_lt measurable_const hd).inter
    (measurableSet_le hd measurable_const)
  have hg (n) : Measurable (g n) := measurable_const.indicator (hS n)
  have hle (x) : ENNReal.ofReal (contact δ s r x y) ≤ ∑' n, g n x := by
    unfold contact
    split
    · rename_i hx
      obtain ⟨n,hn,hn'⟩ := exists_nat_pow_near ((one_le_div hx.1).mpr hx.2) one_lt_two
      have hx' : x ∈ S n := ⟨hx.1,(le_div_iff₀' (by positivity)).mpr
        ((le_div_iff₀ hx.1).mp hn)⟩
      refine le_trans ?_ (le_tsum (fun n => g n x) n)
      rw [show g n x = _ from Set.indicator_of_mem hx' (fun _ => ENNReal.ofReal (a n))]
      refine ENNReal.ofReal_le_ofReal ((Real.rpow_le_rpow (div_nonneg hr.le hx.1.le) hn'.le hs).trans_eq ?_)
      rw [← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2),mul_comm,Real.rpow_mul_natCast
        (by norm_num : (0:ℝ) ≤ 2)]
    · simp
  refine (lintegral_mono hle).trans ?_
  rw [lintegral_tsum (fun n => (hg n).aemeasurable),← series hK hu hr]
  refine tsum_le_tsum fun n => ?_
  unfold g
  rw [lintegral_indicator_const (hS n),ENNReal.ofReal_mul (by positivity)]
  exact mul_le_mul_right (h y _ (by positivity)) _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Packing
end
