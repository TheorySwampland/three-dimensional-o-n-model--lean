module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Reprice.Arc
import Mathlib.Tactic.Ring

/-! Increasing the price of each endpoint is a contraction on the sheet. Its reciprocal power exactly cancels the additional cost under evaluation, including at the empty word. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Reprice

open Critical Network Network.Flow Filter
open Critical.Interaction (Kernel)
open Mobius.Table (Kit Sound)
open scoped Classical
variable {κ : Type} {A B b C D Δ a : ℝ} {F : Frame κ}

def endpoint (C D : ℝ) (w : Flow.Family) : ℝ := (C/D)^w.1

theorem measurable_endpoint (C D : ℝ) : Measurable (endpoint C D) :=
  (measurable_from_nat (f := fun n => (C/D)^n)).comp measurable_length

theorem endpoint_bound (hC : 0 < C) (h : C ≤ D) (w : Flow.Family) : |endpoint C D w| ≤ 1 := by
  have hD := hC.trans_le h
  have hr := (div_pos hC hD).le
  rw [endpoint,abs_of_nonneg (pow_nonneg hr _)]
  exact pow_le_one₀ hr ((div_le_one hD).mpr h)

theorem endpoint_load (hD : 0 < D) (B s : ℝ) (w : Flow.Family) :
    load B D s w * endpoint C D w = load B C s w := by
  rw [load,load,endpoint,div_pow]
  field_simp

def increase (hC : 0 < C) (h : C ≤ D) : Sheet A B b →L[ℝ] Sheet A B b :=
  pullback id measurable_id (fun q => endpoint C D q.2.val)
    ((measurable_endpoint C D).comp (measurable_subtypeVal.comp measurable_snd)) zero_le_one
    (fun _ => endpoint_bound hC h _)

theorem out_increase (hC : 0 < C) (h : C ≤ D) (T : Sheet A B b)
    (u : Width) (w : Flow.Family) :
    out (increase hC h T) (u,w) = endpoint C D w * out T (u,w) := by
  by_cases hw : ∃ y : Index A B b, y.val = w
  · obtain ⟨y,rfl⟩ := hw
    rw [out_apply,out_apply]
    rfl
  have hn : ¬∃ v : Width × Index A B b, Prod.map id Subtype.val v = (u,w) := by
    rintro ⟨v,hv⟩
    exact hw ⟨v.2,congrArg Prod.snd hv⟩
  rw [out,out,Function.extend_apply' _ _ _ hn,Function.extend_apply' _ _ _ hn]
  exact (mul_zero _).symm

theorem value_increase (hC : 0 < C) (h : C ≤ D) (hb : 0 < b) (T : Sheet A B b)
    (u : Width) :
    Flow.value D hb (increase hC h T) u = Flow.value C hb T u := by
  funext w
  rw [Flow.value,Flow.value]
  by_cases hw : w.1 = 0
  · rw [ite_eq_left hw,ite_eq_left hw]
  rw [ite_eq_right hw,ite_eq_right hw,out_increase,
    show endpoint C D (shrink B b hb w) = endpoint C D w from rfl,
    ← mul_assoc,endpoint_load (hC.trans_le h)]

variable [Fintype κ] {K : Kernel 2} {k : Kit κ}

theorem increase_paid (hC : 0 < C) (h : C ≤ D) (hB : 0 < B)
    (hc : Paid K Δ k A B C a) : Paid K Δ k A B D a :=
  fun w hw => (hc w hw).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hC.le h _)
    (pow_nonneg (markPrice_pos hB).le _))

theorem increase_sheet (b : ℝ) (hs : Sound K Δ k A B) (hC : 0 < C) (h : C ≤ D)
    (hc : Paid K Δ k A B C a) (hd : Paid K Δ k A B D a) :
    increase hC h (High.sheet b hs hC hc) = High.sheet b hs (hC.trans_le h) hd := by
  ext q
  let u := max 0 q.1.val
  let w := q.2.val
  let V := weight a (plot K Δ k B) w
  change endpoint C D w * (V / load B C u w) = V / load B D u w
  rw [eq_div_iff (load_pos hs.pos (hC.trans_le h) _ _).ne',mul_comm _ (load B D u w),
    ← mul_assoc,endpoint_load (hC.trans_le h),mul_div_cancel₀ V (load_pos hs.pos hC u w).ne']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Reprice
end
