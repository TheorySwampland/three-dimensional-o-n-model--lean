module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Prepare.Word.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Ring

/-! Ordered angular words after an initial interval. Integrating a new
first letter over that interval costs at most half the weight. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Dyson

open MeasureTheory Real Set

abbrev Word := List (ℝ × Unit)

/-- A leading interval for the evolution, followed by the ordered word.
The final endpoint is allowed for the evolution but excluded from the word. -/
structure Valid (r : ℝ) (l : Word) : Prop where
  radius : r ∈ Icc 0 π
  order : Ordered l
  room : ∀ p ∈ l, r ≤ p.1 ∧ p.1 < π

variable {r t c : ℝ} {l : Word}

theorem Valid.cons (h : Valid r l) (ht : t ∈ Ioo 0 r) : Valid t ((t,())::l) := by
  refine ⟨⟨ht.1.le,(ht.2.trans_le h.radius.2).le⟩,⟨?_,List.pairwise_cons.mpr ⟨?_,h.order.2⟩⟩,?_⟩
  · intro p hp
    rcases List.mem_cons.mp hp with rfl|hp
    · exact ⟨ht.1.le,(ht.2.trans_le h.radius.2).le⟩
    exact h.order.1 p hp
  · exact fun p hp => ht.2.le.trans (h.room p hp).1
  · intro p hp
    rcases List.mem_cons.mp hp with rfl|hp
    · exact ⟨le_rfl,ht.2.trans_le h.radius.2⟩
    exact ⟨ht.2.le.trans (h.room p hp).1,(h.room p hp).2⟩

theorem Valid.full : Valid π [] := by
  exact ⟨⟨pi_pos.le,le_rfl⟩,⟨by simp,by simp⟩,by simp⟩

def price (c : ℝ) (l : Word) : ℝ := cost (fun _ => c) l

theorem price_cons (c t : ℝ) (l : Word) : price c ((t,())::l) = c * price c l := rfl

theorem price_nonneg (hc : 0 ≤ c) (l : Word) : 0 ≤ price c l := cost_nonneg (fun _ => hc) l

def weight (c r : ℝ) (l : Word) : ℝ := exp (2*c*r) * price c l

theorem weight_nonneg (hc : 0 ≤ c) (r : ℝ) (l : Word) : 0 ≤ weight c r l :=
  mul_nonneg (exp_pos _).le (price_nonneg hc _)

theorem price_le_weight (hc : 0 ≤ c) (hr : 0 ≤ r) (l : Word) : price c l ≤ weight c r l :=
  le_mul_of_one_le_left (price_nonneg hc l)
    (one_le_exp_iff.mpr (mul_nonneg (mul_nonneg (by norm_num) hc) hr))

theorem weight_continuous (c : ℝ) (l : Word) :
    Continuous fun t : ℝ => weight c t ((t,())::l) := by
  simp only [weight,price_cons]
  fun_prop

theorem weight_integrable (c r : ℝ) (l : Word) :
    IntegrableOn (fun t : ℝ => weight c t ((t,())::l)) (Ioo 0 r) :=
  (weight_continuous c l).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self

theorem integral_weight (hc : 0 ≤ c) (hr : 0 ≤ r) (l : Word) :
    (∫ t in Ioo 0 r, weight c t ((t,())::l)) ≤ weight c r l / 2 := by
  let f := fun t : ℝ => weight c t l / 2
  have hd (t : ℝ) : HasDerivAt f (weight c t ((t,())::l)) t := by
    have h := ((((hasDerivAt_id' t).const_mul (2*c)).exp).mul_const (price c l)).div_const 2
    refine h.congr_deriv ?_
    rw [weight,price_cons]
    ring
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    ((weight_continuous c l).intervalIntegrable 0 r)
  rw [← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le hr,he]
  exact sub_le_self _ (div_nonneg (weight_nonneg hc 0 l) (by norm_num))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Dyson
