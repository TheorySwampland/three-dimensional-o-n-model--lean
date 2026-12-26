module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Free.Restrict.Trim
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Arrival.Region

/-! A free volume only decreases the horizontal two-point function.
Every discarded term of a positive row has nonnegative weight, so the
same schedule works even before the volume contains the doses. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Free

open NonGaussian Bridge

variable {ν : State} {v w : Dose} {a b : Site → ℝ} {L u c : ℝ} {S : Site → Site → Prop}

theorem response_le_edge (hν : IsFreeBoundaryState betaChi ν) {Λ : Finset Site} (i j : ↥Λ) :
    response (graph Λ) 1 i j ≤ edge ν i.val j.val := by
  rw [response_comm]
  exact response_le_twoPoint hν le_rfl j i

theorem sum_field_le (hv : 0 ≤ v) {f : Site → ℝ} (hf : 0 ≤ f) (Λ : Finset Site) :
    ∑ i : ↥Λ, field Λ v i * f i.val ≤ ∑ i ∈ v.support, v i * f i := by
  calc
    _ = ∑ i ∈ Λ, v i * f i := Finset.sum_coe_sort Λ (fun i => v i * f i)
    _ ≤ ∑ i ∈ Λ ∪ v.support, v i * f i :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left fun i _ _ =>
        mul_nonneg (hv i) (hf i)
    _ = _ := (Finset.sum_subset Finset.subset_union_right fun i _ hi =>
      by rw [Finsupp.notMem_support_iff.mp hi, zero_mul]).symm

theorem row.restrict (h : row ν v a c) (hν : IsFreeBoundaryState betaChi ν)
    (hv : 0 ≤ v) (ha : 0 ≤ a) (Λ : Finset Site) :
    Chain.Row (graph Λ) (field Λ v) (a ∘ Subtype.val) c := by
  intro i
  calc
    _ ≤ ∑ j : ↥Λ, field Λ v j * (edge ν i.val j.val * a j.val) := by
      refine Finset.sum_le_sum fun j _ => ?_
      rw [mul_left_comm, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (response_le_edge hν i j) (hv j.val)) (ha j.val)
    _ ≤ ∑ j ∈ v.support, v j * (edge ν i.val j * a j) :=
      sum_field_le hv (f := fun j => edge ν i.val j * a j)
        (fun j => mul_nonneg (Threshold.twoPoint_nonneg hν _) (ha j)) Λ
    _ ≤ _ := by simpa only [mul_assoc, mul_left_comm, Function.comp_apply] using h i.val

theorem Scale.restrict (hs : Scale ν v a b) (hν : IsFreeBoundaryState betaChi ν)
    (hv : 0 ≤ v) (Λ : Finset Site) :
    Chain.Scale (graph Λ) (field Λ v) (a ∘ Subtype.val) (b ∘ Subtype.val) where
  ha i := hs.ha i.val
  hb i := hs.hb i.val
  plus := hs.plus.restrict hν hv (fun i => (hs.ha i).le) Λ
  minus := hs.minus.restrict hν hv (fun i => (hs.hb i).le) Λ

theorem Cost.restrict (hc : Cost ν v a b c) (hν : IsFreeBoundaryState betaChi ν)
    (hv : 0 ≤ v) (ha : 0 ≤ a) (hb : 0 ≤ b) (Λ : Finset Site) :
    Chain.Dose (graph Λ) (field Λ v) (a ∘ Subtype.val) (b ∘ Subtype.val) c where
  nonneg := hc.nonneg
  total := by
    have he := sum_field_le hv (f := fun i => a i * b i) (fun i => mul_nonneg (ha i) (hb i)) Λ
    simp only [← mul_assoc] at he
    exact he.trans hc.total
  plus := hc.plus.restrict hν hv ha Λ
  minus := hc.minus.restrict hν hv hb Λ

theorem Separated.restrict (hd : Separated ν v a b S) (hν : IsFreeBoundaryState betaChi ν)
    (Λ : Finset Site) :
    Chain.Separated (graph Λ) (field Λ v) (a ∘ Subtype.val) (b ∘ Subtype.val)
      (fun i j => S i.val j.val) where
  bare i j hij := (response_le_edge hν i j).trans (hd.bare i.val j.val hij)
  split i j k hij hk := hd.split i.val j.val k.val hij hk

theorem Schedule.restrict (h : Schedule ν v w a b L u S) (hν : IsFreeBoundaryState betaChi ν)
    (hv : 0 ≤ v) (hw : 0 ≤ w) (Λ : Finset Site) :
    Chain.Schedule (graph Λ) (field Λ v) (field Λ w) (a ∘ Subtype.val) (b ∘ Subtype.val)
      L u (fun i j => S i.val j.val) where
  scale := h.scale.restrict hν (add_nonneg hv hw) Λ
  outer := h.outer.restrict hν hv (fun i => (h.scale.ha i).le) (fun i => (h.scale.hb i).le) Λ
  inner := h.inner.restrict hν hw (fun i => (h.scale.ha i).le) (fun i => (h.scale.hb i).le) Λ
  sep := h.sep.restrict hν Λ
  forward i j := h.forward i.val j.val
  backward i j := h.backward i.val j.val

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Free
