module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Chess.Path
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Chess.Path.Step
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Cycle.Mark.Three

/-! # Two marked edges in an open transfer path -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Chess

private theorem cast_eq_iff {h a b : ℕ} (ha : a < h) (hb : b < h) :
    (a : ZMod h) = (b : ZMod h) ↔ a = b := by
  refine ⟨fun e => ?_, fun e => congrArg (fun v : ℕ => (v : ZMod h)) e⟩
  simpa only [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] using congrArg ZMod.val e

private def markers {R : Type*} [Monoid R] {h : ℕ}
    (X Y : R) (p q : ℕ) (t : ZMod h) : R :=
  (if t = (p : ZMod h) then X else 1) * (if t = (q : ZMod h) then Y else 1)

private theorem word_markers {R : Type*} [Monoid R] (K X Y : R) {h p q : ℕ}
    (hpq : p ≤ q) (hq : q < h) :
    Cycle.word (fun t : ZMod h => markers X Y p q t * K) =
      K^p * X * K^(q-p) * Y * K^(h-q) := by
  let M : ZMod h → R := markers X Y p q
  let N (t : ZMod h) : R := M t * K
  have hp : p < h := hpq.trans_lt hq
  have hprefix : Cycle.segment N 0 p = K^p := by
    refine Cycle.segment_eq_pow N 0 p K fun j hj => ?_
    have hjp : (j : ZMod h) ≠ p := fun e => hj.ne ((cast_eq_iff (hj.trans hp) hp).mp e)
    have hjq : (j : ZMod h) ≠ q := fun e => (hj.trans_le hpq).ne ((cast_eq_iff (hj.trans hp) hq).mp e)
    simp only [N, M, zero_add, markers, ite_eq_right hjp, ite_eq_right hjq, one_mul]
  have htail : Cycle.segment N q (h-q) = M q * K^(h-q) := by
    refine Cycle.segment_marked K M q (Nat.sub_pos_of_lt hq) fun j hj hjh => ?_
    rw [← Nat.cast_add]
    have hjp : ((q+j : ℕ) : ZMod h) ≠ p := fun e => by
      have he := (cast_eq_iff (by omega : q+j < h) hp).mp e
      omega
    have hjq : ((q+j : ℕ) : ZMod h) ≠ q := fun e => by
      have he := (cast_eq_iff (by omega : q+j < h) hq).mp e
      omega
    simp only [M, markers, ite_eq_right hjp, ite_eq_right hjq, one_mul]
  have hmiddle : Cycle.segment N p (q-p) = if p = q then 1 else X * K^(q-p) := by
    by_cases he : p = q
    · subst q
      simp only [Nat.sub_self, Cycle.segment, List.ofFn_zero, List.prod_nil, ite_true]
    · have hm : Cycle.segment N p (q-p) = M p * K^(q-p) := by
        refine Cycle.segment_marked K M p (Nat.sub_pos_of_lt (lt_of_le_of_ne hpq he)) fun j hj hjq => ?_
        rw [← Nat.cast_add]
        have h₁ : ((p+j : ℕ) : ZMod h) ≠ p := fun e => by
          have h' := (cast_eq_iff (by omega : p+j < h) hp).mp e
          omega
        have h₂ : ((p+j : ℕ) : ZMod h) ≠ q := fun e => by
          have h' := (cast_eq_iff (by omega : p+j < h) hq).mp e
          omega
        simp only [M, markers, ite_eq_right h₁, ite_eq_right h₂, one_mul]
      rw [hm, ite_eq_right he]
      have hc : (p : ZMod h) ≠ q := fun e => he ((cast_eq_iff hp hq).mp e)
      simp only [M, markers, ite_true, ite_eq_right hc, mul_one]
  have hsegments : Cycle.word N =
      Cycle.segment N 0 p * Cycle.segment N p (q-p) * Cycle.segment N q (h-q) := by
    rw [Cycle.word_eq_segment]
    calc
      _ = Cycle.segment N 0 (p+(q-p)+(h-q)) := congrArg (Cycle.segment N 0) (by omega)
      _ = _ := by
        rw [Cycle.segment_add N 0 (p+(q-p)) (h-q), Cycle.segment_add N 0 p (q-p)]
        simp only [zero_add, Nat.add_sub_of_le hpq]
  change Cycle.word N = _
  rw [hsegments, hprefix, hmiddle, htail]
  by_cases he : p = q
  · subst p
    simp only [M, markers, ite_true, mul_one, Nat.sub_self, pow_zero, mul_assoc]
  · have hc : (q : ZMod h) ≠ p := fun e => he ((cast_eq_iff hq hp).mp e).symm
    simp only [M, markers, ite_eq_right he, ite_eq_right hc, ite_true, one_mul, mul_assoc]

variable {I : Type*}

private theorem prod_one_step (h : ℕ) (g : I → I → ℂ) (p : ℕ) (hp : p < h)
    (x : Fin (h+1) → I) :
    (∏ i : Fin h, if i.val = p then g (x i.castSucc) (x i.succ) else 1) = atStep h g p x := by
  let j : Fin h := ⟨p,hp⟩
  rw [Finset.prod_eq_single_of_mem j (Finset.mem_univ _)]
  · simpa only [j, ite_true] using (atStep_fin h g j x).symm
  · intro i _ hi
    exact ite_eq_right (fun e => hi (Fin.ext e))

variable [Fintype I] [DecidableEq I]

/-- Two step ratios insert two matrices in the ordered open path. If the steps
coincide, their ratio product must agree with the ratio of the product. -/
theorem openPath_two (K X Y : Matrix I I ℂ) (hK : ∀ i j, K i j ≠ 0)
    (hXY : ∀ i j, ratio K X i j * ratio K Y i j = ratio K (X*Y) i j)
    (h p q : ℕ) (hpq : p ≤ q) (hq : q < h) :
    openPath K h (fun x => atStep h (ratio K X) p x * atStep h (ratio K Y) q x) =
      K^p * X * K^(q-p) * Y * K^(h-q) := by
  have hp : p < h := hpq.trans_lt hq
  let B (i : Fin h) := markers X Y p q (i.val : ZMod h) * K
  refine (openPath_ratio K h _ B hK ?_).trans (word_markers K X Y hpq hq)
  intro x
  rw [← prod_one_step h (ratio K X) p hp x, ← prod_one_step h (ratio K Y) q hq x,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hip := cast_eq_iff i.isLt hp
  have hiq := cast_eq_iff i.isLt hq
  by_cases h₁ : i.val = p <;> by_cases h₂ : i.val = q
  · simp only [B, markers, hip, hiq, ite_eq_left h₁, ite_eq_left h₂]
    exact hXY _ _
  · simp only [B, markers, hip, hiq, ite_eq_left h₁, ite_eq_right h₂, mul_one, ratio]
  · simp only [B, markers, hip, hiq, ite_eq_right h₁, ite_eq_left h₂, one_mul, ratio]
  · simp only [B, markers, hip, hiq, ite_eq_right h₁, ite_eq_right h₂, one_mul, div_self (hK _ _)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Chess
end
