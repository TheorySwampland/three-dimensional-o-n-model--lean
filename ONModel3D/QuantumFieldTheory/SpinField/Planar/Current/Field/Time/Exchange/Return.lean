module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Weak.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Arrival.Quadratic
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Remaining
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Switch.Result
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Arrival.Total

/-! At the first arrival only the physical time already paid is
recorded. The ordinary marked law also includes the clock in the
closing path. Separate it exactly before estimating the two-leg term. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Exchange

open MeasureTheory NonGaussian Bridge
open Scaling.Thermal.Length
open scoped ENNReal
open Arrival (enter enter_add enter_mul enter_mono)
open Time.Weak (point)


variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
    (W : Bridge.Graph I E) {Q r : I → ℝ} {b : I}

private theorem paid (hr : 0 ≤ r) (hr' : r ≤ Q) (x b i : I) :
    Marked.total W r x b (fun s => ENNReal.ofReal (Q i - s i)) =
      ENNReal.ofReal (response W r x b * (Q i-r i) + pairResponse W r x b i / 2) := by
  have hm : Measurable fun s : I → ℝ => ENNReal.ofReal (Q i-s i) :=
    (measurable_const.sub (measurable_pi_apply _)).ennreal_ofReal
  have hf := Marked.law_finite W x b hr
  have hn : ∀ᵐ t ∂Marked.law W r x b, 0 ≤ Q i - t 0 i :=
    (Marked.law_bound W x b hr).mono fun _ h => sub_nonneg.mpr ((h.2 i).trans (hr' i))
  have hi := Chain.integrable_end W hr x b (continuous_apply i)
  have hu : Integrable (fun t => Q i - t 0 i) (Marked.law W r x b) :=
    (integrable_const _).sub hi
  rw [Marked.law_total W _ _ _ hm,← ofReal_integral_eq_lintegral_ofReal hu hn,
    integral_sub (integrable_const _) hi,integral_const,Marked.law_real W x b hr,
    smul_eq_mul,Chain.remaining_law W hr]
  congr 1
  ring

def loop (Q : I → ℝ) (x b i : I) : ℝ≥0∞ :=
  enter W Q x (· = b) fun _ r => ENNReal.ofReal (pairResponse W r b b i / 2)

theorem decompose (hq : 0 ≤ Q) (x b i : I) :
    ENNReal.ofReal (pairResponse W Q x b i / 2) =
      (enter W Q x (· = b) fun _ r =>
        ENNReal.ofReal (response W r b b * (Q i-r i))) + loop W Q x b i := by
  have hm : Measurable fun s : I → ℝ => ENNReal.ofReal (Q i-s i) :=
    (measurable_const.sub (measurable_pi_apply _)).ennreal_ofReal
  have hp := paid W hq le_rfl x b i
  rw [sub_self,mul_zero,zero_add] at hp
  rw [← hp,Arrival.marked_first W (A := (· = b)) hm (.inl rfl),loop,
    ← enter_add W
      (F := fun _ r => ENNReal.ofReal (response W r b b * (Q i-r i)))
      (H := fun _ r => ENNReal.ofReal (pairResponse W r b b i / 2))
      (fun _ => ((continuous_response W b b).mul
      (continuous_const.sub (continuous_apply i))).measurable.ennreal_ofReal)
      (fun _ => ((continuous_pairResponse W b b i).div_const 2).measurable.ennreal_ofReal)]
  have he (r : I → ℝ) (hr : 0 ≤ r) (hr' : r ≤ Q) :
      Marked.total W r b b (fun s => ENNReal.ofReal (Q i-s i)) =
        ENNReal.ofReal (response W r b b * (Q i-r i)) + ENNReal.ofReal (pairResponse W r b b i / 2) := by
    rw [paid W hr hr',ENNReal.ofReal_add
      (mul_nonneg (response_nonneg ..) (sub_nonneg.mpr (hr' i)))
      (div_nonneg (pairResponse_nonneg _ hr ..) zero_le_two)]
  exact le_antisymm
    (enter_mono W hq fun _ h r hr hr' _ => by rw [h,he r hr hr'])
    (enter_mono W hq fun _ h r hr hr' _ => by rw [h,he r hr hr'])

theorem loop_le (hq : 0 ≤ Q) (hb : 0 < Q b) (x i : I) :
    loop W Q x b i ≤ ENNReal.ofReal (pairResponse W Q b b i / (2 * Q b)) *
      ENNReal.ofReal (response W Q x b) := by
  let c := pairResponse W Q b b i / (2 * Q b)
  have hc : 0 ≤ c := div_nonneg (pairResponse_nonneg W hq ..) (by positivity)
  rw [← Scaling.Thermal.Length.Weak.terminal_visit W (A := (· = b)) hq x rfl,
    Arrival.visit_self W hq]
  let R (j : I) (r : I → ℝ) := ENNReal.ofReal (response W r j b)
  have hm (j) : Measurable (R j) := (continuous_response W j b).measurable.ennreal_ofReal
  rw [← enter_mul W _ hm]
  refine enter_mono W hq fun j hj r hr hr' he => ?_
  change ENNReal.ofReal _ ≤ ENNReal.ofReal c * ENNReal.ofReal (response W r j b)
  rw [hj,← ENNReal.ofReal_mul hc,response_self W hr,he b rfl]
  refine ENNReal.ofReal_le_ofReal ((div_le_div_of_nonneg_right (pairResponse_mono W hr hr' b b i)
    zero_le_two).trans_eq ?_)
  unfold c
  field_simp

theorem real_decompose (hq : 0 ≤ Q) (hu : Q ≤ 1) (x b i : I) :
    pairResponse W Q x b i / 2 = point W Q x b i + (loop W Q x b i).toReal := by
  have h₁ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (Time.Weak.marked_le W x b hq hu i)
  have h₂ : loop W Q x b i ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (le_trans (le_add_of_nonneg_left (by exact zero_le)) (decompose W hq x b i).ge)
  have ht := congrArg ENNReal.toReal (decompose W hq x b i)
  rw [ENNReal.toReal_ofReal (div_nonneg (pairResponse_nonneg W hq ..) zero_le_two),
    ENNReal.toReal_add h₁ h₂] at ht
  exact ht

theorem marked_le (hq : 0 ≤ Q) (hu : Q ≤ 1) (hb : 0 < Q b) (x i : I) :
    pairResponse W Q x b i ≤ 2 * point W Q x b i +
      response W Q x b * (pairResponse W Q b b i / Q b) := by
  have ht := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    ENNReal.ofReal_ne_top) (loop_le W hq hb x i)
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal
    (div_nonneg (pairResponse_nonneg W hq ..) (by positivity)),
    ENNReal.toReal_ofReal (response_nonneg ..), mul_comm (2:ℝ) (Q b),← div_div] at ht
  linarith only [real_decompose W hq hu x b i,ht]

theorem double_le (hq : 0 ≤ Q) (hu : Q ≤ 1) (hb : 0 < Q b) (z i : I) :
    (response W Q i z - 2 * response W Q i b * response W Q z b / Q b) *
      pairResponse W Q b b i ≤ 4 * response W Q i b * point W Q z b i := by
  have h := pairResponse_triangle W hq b b z i
  rw [response_comm W Q z i,response_comm W Q b i,pairResponse_comm W Q b z] at h
  have ht := mul_le_mul_of_nonneg_right (marked_le W hq hu hb z i) (response_nonneg W Q i b)
  simp only [div_eq_mul_inv] at ht ⊢
  linarith only [h,ht]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Exchange
end
