module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Measure
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Insert

/-! Pull an ordinary magnetic sheet back from a sheet with a stronger price for every successive pair of marks. The geometric weights and the normalization of the empty diagram are unchanged. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade

open Filter
open scoped Topology

variable {κ : Type} {F : Frame κ} {a A B b : ℝ}

def boost (a : ℝ) (V : Family → ℝ) (w : Family) : ℝ := a^total w * V w

theorem cancel (ha : 1 ≤ a) (V : Family → ℝ) : boost a⁻¹ (boost a V) = V := by
  funext w
  rw [boost,boost,inv_pow,inv_mul_cancel_left₀ (pow_ne_zero _ (zero_lt_one.trans_le ha).ne')]

def discount (ha : 1 ≤ a) : Sheet A B b →L[ℝ] Sheet A B b :=
  pullback id measurable_id (fun p => (a⁻¹)^total p.2.val)
    ((measurable_from_nat (f := fun n : ℕ => (a⁻¹)^n)).comp
      (measurable_total.comp (measurable_subtypeVal.comp measurable_snd)))
    zero_le_one fun p => by
      have h := (inv_pos.mpr (zero_lt_one.trans_le ha)).le
      rw [abs_of_nonneg (pow_nonneg h _)]
      exact pow_le_one₀ h (inv_le_one_of_one_le₀ ha)

theorem out_discount (ha : 1 ≤ a) (T : Sheet A B b) (u : Width) (w : Family) :
    out (discount ha T) (u,w) = (a⁻¹)^total w * out T (u,w) := by
  by_cases h : ∃ y : Index A B b, y.val = w
  · obtain ⟨y,rfl⟩ := h
    rw [out_apply,out_apply]
    rfl
  have hn : ¬∃ v : Width × Index A B b, Prod.map id Subtype.val v = (u,w) := by
    rintro ⟨v,hv⟩
    exact h ⟨v.2,congrArg Prod.snd hv⟩
  rw [out,out,Function.extend_apply' _ _ _ hn,Function.extend_apply' _ _ _ hn]
  exact (mul_zero _).symm

theorem total_shrink (B : ℝ) (hb : 0 < b) (w : Family) :
    total (shrink B b hb w) = total w := by
  refine Finset.sum_congr rfl fun i _ => ?_
  change (Item.scale _ (w.2 i)).height = _
  cases w.2 i <;> rfl

theorem value_discount (ha : 1 ≤ a) (C : ℝ) (hb : 0 < b) (T : Sheet A B b) (u : Width) :
    value C hb (discount ha T) u = boost a⁻¹ (value C hb T u) := by
  funext w
  rw [boost,value,value]
  by_cases h : w.1 = 0
  · have hi : IsEmpty (Fin w.1) := by rw [h]; infer_instance
    rw [ite_eq_left h,ite_eq_left h,total,Finset.sum_of_isEmpty,pow_zero,one_mul]
  rw [ite_eq_right h,ite_eq_right h,out_discount,total_shrink,mul_left_comm]

structure Gain (F : Frame κ) (o : F.Tables) where
  a : ℝ
  one : 1 ≤ a
  sheet : F.Tables
  base : discount one sheet = o

namespace Gain

variable {o : F.Tables} (t : Gain F o) {P : Type} [MeasurableSpace P]

/-- A scalar or fixed-coordinate output is analytic by bounded precomposition. -/
def scalar (S : F.Quantity o P) : F.Quantity t.sheet P where
  weight := S.weight
  form V := S.form (boost t.a⁻¹ V)
  map := S.map ∘ discount t.one
  analytic := S.analytic.comp_of_eq ((discount t.one).analyticAt _) t.base
  eval := by
    have ht : Tendsto (discount t.one) (𝓝 t.sheet) (𝓝 o) :=
      by simpa only [t.base] using (discount t.one).continuous.tendsto t.sheet
    filter_upwards [ht.eventually S.eval] with x hx u p
    rw [Function.comp_apply,hx,value_discount]

end Gain
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade
end
