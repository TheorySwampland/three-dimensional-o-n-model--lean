module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Visit
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Remaining
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Window

/-! An absolute time insertion can be read on the near chain before or after an arbitrary weak outer bridge. No normalization by the outer response is needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain

open MeasureTheory
open scoped ENNReal
open Sector
variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
    (g : Graph I E) {q r : I → ℝ} {a b x : I} {p n : I → ℕ} {S : Finset I}

variable {f : (I → ℝ) → ℝ} {A : Reading I}

theorem read_end (a b : I) (hq : 0 ≤ q) (hQ : q ≤ 1)
    (hf : Continuous f) (hn : ∀ r, 0 ≤ r → r ≤ q → 0 ≤ f r)
    (ha : ∀ r, 0 ≤ r → r ≤ 1 → A r = Z g r * ENNReal.ofReal (f r)) :
    act (bare g a b) A q = Z g q *
      ENNReal.ofReal (∫ t, f (t 0) ∂Marked.law g q a b) := by
  let F (r : I → ℝ) := ENNReal.ofReal (f r)
  have hm : Measurable F := hf.measurable.ennreal_ofReal
  have he : act (bare g a b) A q = act (bare g a b) (Z g * F) q :=
    le_antisymm (act_mono le_rfl hq hQ (fun r hr hu => (ha r hr hu).le))
      (act_mono le_rfl hq hQ (fun r hr hu => (ha r hr hu).ge))
  rw [he,bare_act g hm,Marked.law_total _ _ _ _ hm,
    ofReal_integral_eq_lintegral_ofReal (integrable_end g hq a b hf)
      ((Marked.law_bound g a b hq).mono fun t ht => hn _ ht.1 ht.2)]

theorem read_time (a b x : I) (hq : 0 ≤ q) (hQ : q ≤ 1)
    (hf : Continuous f) (hn : ∀ r, 0 ≤ r → 0 ≤ f r)
    (ha : ∀ r, 0 ≤ r → r ≤ 1 → A r = Z g r * ENNReal.ofReal (f r)) :
    timed x (bare g a b) A q = Z g q *
      ENNReal.ofReal (∫ t, (q x - t 0 x) * f (t 0) ∂Marked.law g q a b) := by
  refine read_end g a b hq hQ (f := fun r => (q x-r x)*f r)
    ((continuous_const.sub (continuous_apply _)).mul hf)
    (fun _ hr hu => mul_nonneg (sub_nonneg.mpr (hu x)) (hn _ hr)) ?_
  intro r hr hu
  rw [spend,ha r hr hu,mul_left_comm,ENNReal.ofReal_mul' (hn _ hr)]

theorem read_simple (a b : I) (hq : 0 ≤ q) :
    act (bare g a b) (Z g) q = Z g q * ENNReal.ofReal (response g q a b) := by
  simpa only [mul_one,Marked.total_one g hq] using
    bare_act g (F := 1) measurable_const q a b

theorem time_simple (a b x : I) (hq : 0 ≤ q) (hQ : q ≤ 1) :
    timed x (bare g a b) (Z g) q = Z g q * ENNReal.ofReal (pairResponse g q a b x / 2) := by
  simpa only [mul_one,time_law g hq] using
    read_time g a b x hq hQ (A := Z g) (f := fun _ => 1) continuous_const
      (fun _ _ => zero_le_one) (by simp)

theorem switch_time (hq : 0 ≤ q) (hQ : q ≤ 1) (a b i j x : I) :
    (∫ t, pairResponse g (t 0) i j x / 2 ∂Marked.law g q a b) =
      ∫ t, (q x - t 0 x) * response g (t 0) a b ∂Marked.law g q i j := by
  have ht := congrFun (timed_comm x (bare g i j) (bare g a b) (measurable_Z g)) q
  have hl (t : History I) (h : 0 ≤ t 0) := div_nonneg (pairResponse_nonneg g h i j x) zero_le_two
  have hr (t : History I) (h : t 0 ≤ q) :=
    mul_nonneg (sub_nonneg.mpr (h x)) (response_nonneg g (t 0) a b)
  rw [read_time g i j x hq hQ (continuous_response g a b) (fun _ _ => response_nonneg ..)
      (fun _ h _ => read_simple g a b h),
    read_end g a b hq hQ ((continuous_pairResponse g i j x).div_const 2)
      (fun _ h _ => div_nonneg (pairResponse_nonneg g h i j x) zero_le_two)
      (fun _ h hu => time_simple g i j x h hu)] at ht
  have he := congrArg ENNReal.toReal
    ((ENNReal.mul_right_inj (Z_pos g q).ne' (Z_top g q)).mp ht.symm)
  rwa [ENNReal.toReal_ofReal (integral_nonneg_of_ae
    ((Marked.law_bound g a b hq).mono fun t h => hl t h.1)),
    ENNReal.toReal_ofReal (integral_nonneg_of_ae
    ((Marked.law_bound g i j hq).mono fun t h => hr t h.2))] at he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain
end
