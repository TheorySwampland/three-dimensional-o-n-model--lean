module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Even.Matrix
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Choose different positive and negative pairing weights. Each surplus occurrence of one test then costs one factor of the cross pair. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Even

open Collision Filter
open scoped Topology

/-- Positive and negative multiplicities at the first and second test. -/
def word (F : Stable.Data Bool) (x y : Bool) (a b c d : ℕ) : ℝ :=
  (F (List.replicate a x ++ List.replicate c y)
     (List.replicate b x ++ List.replicate d y)).re

variable {F : Stable.Data Bool} {A D : ℝ} (h : Bounds F A D) {x y : Bool} {a b c d k : ℕ}

include h

theorem Bounds.nonneg : 0 ≤ D :=
  (h.stable.nonneg [true] [false]).trans_eq (h.cross true false (by decide))

theorem Bounds.lt : D < A :=
  (h.cross true false (by decide)).symm.trans_lt (h.pair true false)

private theorem Bounds.weighted_aux (hne : x ≠ y) (hk : b+k ≤ a)
    {t : ℝ} (ht : 0 < t) (hlt : D ≤ t) (hta : t ≤ A) :
    word F x y a b c d ≤ ((a+c).factorial : ℝ) * A^(a+c) * t^k := by
  let r (z : Bool) := if z = x then t else A
  let s (z : Bool) := if z = x then A / t else 1
  have hA := h.unit
  have hA' : 0 < A := zero_lt_one.trans_le hA
  have hr : 0 ≤ r := fun z => by dsimp [r]; split <;> positivity
  have hs : 0 ≤ s := fun z => by dsimp [s]; split <;> positivity
  have hp (i j) : (F [i] [j]).re ≤ r i * s j := by
    by_cases hi : i = x
    · subst i
      by_cases hj : j = x
      · subst j
        simpa only [r,s,ite_true,mul_div_cancel₀ _ ht.ne'] using (h.pair x x).le
      simpa only [r,s,ite_true,ite_eq_right hj,mul_one] using
        (h.cross x j (Ne.symm hj)).trans_le hlt
    by_cases hj : j = x
    · subst j
      simpa only [r,s,ite_eq_right hi,ite_true] using
        (h.pair i x).le.trans (le_mul_of_one_le_right hA'.le ((one_le_div ht).mpr hta))
    simpa only [r,s,ite_eq_right hi,ite_eq_right hj,mul_one] using (h.pair i j).le
  have hb := h.stable.weighted_bound
    (List.replicate a x ++ List.replicate c y)
    (List.replicate b x ++ List.replicate d y) r s hr hs (fun i _ j _ => hp i j)
  rw [h.stable.norm_eq] at hb
  refine hb.trans ?_
  simp only [List.length_append,List.length_replicate,List.map_append,List.map_replicate,
    List.prod_append,List.prod_replicate,r,s,ite_true,ite_eq_right hne.symm,one_pow,mul_one]
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le hk
  have he : t ^ (b+k+l) * (A/t)^b = A^b * t^k * t^l := by
    rw [div_pow,pow_add,pow_add]
    field_simp
  rw [mul_assoc,mul_assoc _ (A ^ (b+k+l+c)) (t^k)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc
    _ = A^(b+c)*t^l*t^k := by
      rw [mul_right_comm (t^_) (A^c) ((A/t)^b),he,pow_add A]
      ring
    _ ≤ A^(b+c)*A^l*t^k := by
      gcongr
    _ = A^(b+c+l)*t^k := by rw [pow_add A (b+c) l]
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hA (by omega)) (by positivity)

theorem Bounds.weighted (hne : x ≠ y) (hk : b+k ≤ a) :
    word F x y a b c d ≤ ((a+c).factorial : ℝ) * A^(a+c) * D^k := by
  have ht : Tendsto (fun t : ℝ => ((a+c).factorial : ℝ) * A^(a+c) * t^k)
      (𝓝[>] D) (𝓝 (((a+c).factorial : ℝ) * A^(a+c) * D^k)) :=
    tendsto_const_nhds.mul ((tendsto_id.mono_left nhdsWithin_le_nhds).pow k)
  refine ge_of_tendsto ht ?_
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds h.lt)] with t hdt hta
  exact h.weighted_aux hne hk (h.nonneg.trans_lt hdt) (le_of_lt hdt) (le_of_lt hta)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Even
end
