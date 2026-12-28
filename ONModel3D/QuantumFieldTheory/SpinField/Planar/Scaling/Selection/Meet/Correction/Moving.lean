module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Correction.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Taylor.Window
import Mathlib.Tactic.Positivity

/-! A single continuous signed law reads every bounded column up
to arbitrary power accuracy. Both the depth of the column and
its values may change throughout the comparison. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Correction

open Reference Reading Clipping Green Trajectory Finset Asymptotics Filter
open scoped Classical

variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {l : Filter ι} {a : ι → ℝ} {T : ι → ℤ → Tower E} {w : ℕ → ℕ → ℝ}
    {R : ι → ℕ}

theorem accumulate (ha : PositiveScale l a) (hr : Reports l a T w) (i : Position l a)
    (hR : Slow l a (fun s => (R s:ℝ))) {k D m : ℕ}
    (hw : w k =O[atTop] (fun n => (n+1:ℝ)^D)) (hk : 2*(m+1) ≤ k) :
    (fun s => ∑ n ∈ range (R s), ((T s (i.val s)).law (n+1)).moment k) =O[l]
      fun s => a s ^ m := by
  obtain ⟨d,hd,hm⟩ := hr.position ha i (show 2 ≤ k by omega)
  choose u hu hv using fun s => exists_max_image (range (R s+1)) (fun n => |w k n|)
    (nonempty_range_iff.mpr (Nat.succ_ne_zero _))
  have hu' : Slow l a (fun s => (u s:ℝ)) := by
    refine fun ε hε => (IsBigO.of_norm_le fun s => ?_).trans (hR ε hε)
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
    exact Nat.cast_le.mpr (Nat.le_of_lt_succ (mem_range.mp (hu s)))
  have hv' : Slow l a (fun s => |w k (u s)|) :=
    fun ε hε => (Taylor.slow_weight ha hu' hw ε hε).abs_left
  refine Taylor.arbitrary (C := 1) (k := k) ha (by omega) hd
    ((Taylor.slow_add hR (Taylor.slow_const ha 1)).mul hv') ?_
  filter_upwards [hm] with s hs
  refine ⟨sum_nonneg fun n _ => sum_nonneg fun x hx => ?_,?_⟩
  · exact mul_nonneg (div_nonneg (add_nonneg
      (((T s (i.val s)).law (n+1)).left x hx) (((T s (i.val s)).law (n+1)).right x hx))
      (by norm_num)) (by positivity)
  have h (n) (hn : n ∈ range (R s)) :
      ((T s (i.val s)).law (n+1)).moment k ≤ (|w k (u s)| * d s)^k := by
    refine (hs.2 n).trans ((le_abs_self _).trans ?_)
    rw [abs_pow,abs_mul,abs_of_nonneg hs.1]
    exact pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) hs.1)
      (mul_le_mul_of_nonneg_right (hv s n
        (mem_range.mpr ((mem_range.mp hn).trans (Nat.lt_succ_self _)))) hs.1) _
  refine (sum_le_sum h).trans ?_
  rw [sum_const,card_range,nsmul_eq_mul,one_mul,mul_assoc,mul_pow ((R s:ℝ)+1)]
  exact mul_le_mul_of_nonneg_right ((le_add_of_nonneg_right zero_le_one).trans
    (le_self_pow₀ (by simp : 1 ≤ (R s:ℝ)+1) (by omega : k ≠ 0)))
    (pow_nonneg (mul_nonneg (abs_nonneg _) hs.1) _)

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {B : Reading.Tests A E} {p q : ι → ℤ → Letters A} {L : Exhaustion} {C : ℝ}

theorem moving (Q : ∀ s i, Sample B (q s i))
    (H : ∀ s i, (reports L Q p s i).Control (w 2) C)
    (ha : PositiveScale l a) (hr : Reports l a (reports L Q p) w)
    (i : Position l a) (hR : Slow l a (fun s => (R s:ℝ)))
    (hw : ∀ k : ℕ, 2 ≤ k → ∃ D : ℕ, w k =O[atTop] (fun n => (n+1:ℝ)^D))
    {X : ∀ s, (↥(L.box (R s)) → A) → ℝ} (hX : ∀ᶠ s in l, ∀ x, |X s x| ≤ 1)
    (m : ℕ) :
    (fun s => corrected (laws Q) H s (i.val s) (B.expand (L.box (R s)) (X s)) -
      ∑ x, entries (p s (i.val s)) (L.box (R s)) x * X s x) =O[l] fun s => a s ^ m := by
  let k := 2*(m+1)
  obtain ⟨D,hD⟩ := hw k (by unfold k; omega)
  have hb := accumulate ha hr i hR hD (show 2*(m+1) ≤ k from le_rfl)
  refine IsBigO.trans ?_ (hb.const_mul_left (2*3^k*(2*1)))
  apply IsBigO.of_norm_eventuallyLE
  filter_upwards [hX] with s hs
  rw [Real.norm_eq_abs]
  exact bias (Q s (i.val s)) (H s (i.val s)) hs k

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Correction
