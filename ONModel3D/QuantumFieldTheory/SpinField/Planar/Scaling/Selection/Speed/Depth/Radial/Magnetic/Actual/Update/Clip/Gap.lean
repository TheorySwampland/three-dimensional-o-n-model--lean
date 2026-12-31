module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Dual.Result
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-! Price the exact residual of two probability rows and a finite
posterior series, before improving it with the small-panel expansion. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Clip

open Finset Reference
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Reverse (Test Row Cost lift normAt normAt_mono normAt_nonneg)
open Actual.Update.Dual (Priced reading reading_one)
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {p q : Letters A} {s n k l a b m : ℕ} {B D : ℝ}
    {F G : Row A s} {H : Layers A}
    {K : Channel (width m) A} {hc : Meet.Mixing.Interior K}
    {hq : ∀ S x, 0 < entries q S x}

def gap (hc : Meet.Mixing.Interior K) (hq : ∀ S x, 0 < entries q S x)
    (n : ℕ) (H : Layers A) (F G : Row A s) : Row A s :=
  F - ∑ i ∈ range (n+1), reading hc hq i H G

theorem gap_zero (h : F 1 = G 1) : gap hc hq n H F G 1 = 0 := by
  rw [gap,sum_range_succ',LinearMap.sub_apply,LinearMap.add_apply,LinearMap.sum_apply]
  have hu : response hc hq s 0 (fun _ => H) 1 = 1 := Meet.Coefficient.preserve _ _ _
  simp only [reading_one,sum_const_zero,zero_add]
  rw [h,reading,LinearMap.comp_apply,hu,sub_self]

theorem raise (hf : Priced p k a B F) (hB : 0 ≤ B)
    (hk : k ≤ l) (ha : a ≤ b) (hb : B ≤ D) : Priced p l b D F := by
  intro N hn f
  exact (hf N hn f).trans (mul_le_mul (mul_le_mul hb (pow_le_pow_right₀
    (le_add_of_nonneg_right (Nat.cast_nonneg _)) ha) (by positivity) (hB.trans hb))
    (normAt_mono p hk f) (normAt_nonneg _ _ _) (mul_nonneg (hB.trans hb) (by positivity)))

theorem gap_cost {C : ℕ → ℝ} (hf : Priced q k a B F) (h : F 1 = G 1)
    (hg : ∀ i ∈ range (n+1), Priced q k a (C i) (reading hc hq i H G)) :
    Cost q k a (B + ∑ i ∈ range (n+1), C i) (gap hc hq n H F G) := by
  refine ⟨gap_zero h,fun r hr f => ?_⟩
  rw [gap,LinearMap.sub_apply,LinearMap.sum_apply,add_mul,add_mul,sum_mul,sum_mul]
  exact (abs_sub _ _).trans (add_le_add (hf _ hr f)
    ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => hg i hi r hr f)))

theorem gap_truncate {M r : ℕ} (hs : M ≤ s) (hr : r ≤ M) (f : Test A r)
    {C : ℕ → ℝ} {E : ℝ}
    (ht : ∀ i ∈ range (n+1),
      |reading hc hq i H G (lift (hr.trans hs) f) -
        G (lift hs (posterior hc hq M i H (lift hr f)))| ≤ C i * E) :
    |gap hc hq n H F G (lift (hr.trans hs) f)| ≤
      |F (lift (hr.trans hs) f) -
        G (lift hs (∑ i ∈ range (n+1), posterior hc hq M i H (lift hr f)))| +
      (∑ i ∈ range (n+1), C i) * E := by
  rw [gap,LinearMap.sub_apply,LinearMap.sum_apply,map_sum,map_sum,sum_mul]
  refine (abs_sub_le _ _ _).trans (add_le_add le_rfl ?_)
  rw [abs_sub_comm,← sum_sub_distrib]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum ht)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Clip
end
