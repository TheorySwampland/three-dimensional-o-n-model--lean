module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Live.Mask.Change
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Climb

/-! Isolate the increment from a prefix to a stopped path by keeping
exactly the later strengths. No new observation equation is used. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Low

open Matrix Finset Schatten Endpoint

variable {V : Type} [Fintype V] [DecidableEq V] {K m t : ℕ} {F : Flow V K}
  {site : Fin K → V} {γ : Fin K → ℝ} {s : V → ℕ} {start : V → Fin m → ℕ}

namespace Flow

/-- The part of the path after reading the first `t` reports, with the
same initial levels. -/
def tail (F : Flow V K) (t : ℕ) : Flow V K where
  two j x y := F.two j x y - F.two (min j t) x y + F.two 0 x y
  three j x y z := F.three j x y z - F.three (min j t) x y z + F.three 0 x y z
  first := F.first
  second := F.second
  third := F.third
  θ k := if k.val < t then 0 else F.θ k
  τ := F.τ
  τ_le := F.τ_le
  two_succ k hk x y := by
    by_cases h : k.val < t
    · simp [h,min_eq_left h.le]
    · have ht : t ≤ k.val := le_of_not_gt h
      rw [ite_eq_right h,min_eq_right ht,min_eq_right (ht.trans (Nat.le_succ _)),F.two_succ k hk]
      ring
  three_succ k hk x y z := by
    by_cases h : k.val < t
    · simp [h,min_eq_left h.le]
    · have ht : t ≤ k.val := le_of_not_gt h
      rw [ite_eq_right h,min_eq_right ht,min_eq_right (ht.trans (Nat.le_succ _)),F.three_succ k hk]
      ring

omit [Fintype V] [DecidableEq V] in
theorem tail_pair (ht : t ≤ F.τ) (s : V → ℕ) :
    (F.tail t).frozenTwo s - Matrix.of ((F.tail t).two 0) =
      F.frozenTwo s - (F.cut t ht).frozenTwo s := by
  ext x y
  simp only [frozenTwo,Matrix.sub_apply,Matrix.of_apply,tail,cut,Nat.zero_min,
    sub_self,zero_add,add_sub_cancel_right,min_assoc,min_eq_right ht]

omit [Fintype V] [DecidableEq V] in
theorem tail_triple (ht : t ≤ F.τ) (s : V → ℕ) :
    (F.tail t).frozenThree s - initThree (F.tail t) =
      F.frozenThree s - (F.cut t ht).frozenThree s := by
  ext x y
  simp only [frozenThree,initThree,Matrix.sub_apply,Matrix.of_apply,tail,cut,Nat.zero_min,
    sub_self,zero_add,add_sub_cancel_right,min_assoc,min_eq_right ht]

omit [Fintype V] [DecidableEq V] in
theorem still_tail (F : Flow V K) (t : ℕ) (γ : Fin K → ℝ) (site : Fin K → V) (s : V → ℕ) :
    ((F.tail t).still γ site).frozenTwo s = ((F.still γ site).tail t).frozenTwo s := by
  ext x y
  let n := min (min (s x) (s y)) F.τ
  let d (j : Fin K) := F.θ j * (γ j * F.three 0 (site j) x y)
  have he : (∑ j : Fin K with j.val < n, (if j.val < t then 0 else F.θ j) *
      (γ j * F.three 0 (site j) x y)) = (∑ j : Fin K with j.val < n, d j) -
        ∑ j : Fin K with j.val < min n t, d j := by
    rw [sum_filter,sum_filter,sum_filter,← sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    by_cases h : j.val < n <;> by_cases h' : j.val < t <;> simp [h,h',lt_min_iff,d]
  simp only [frozenTwo,Matrix.of_apply,still,tail,Nat.zero_min,sub_self,zero_add]
  rw [he]
  simp [d,n]
  abel

omit [Fintype V] [DecidableEq V] in
theorem tail_rest (ht : t ≤ F.τ) (γ : Fin K → ℝ) (site : Fin K → V) (s : V → ℕ) :
    F.frozenTwo s - (F.still γ site).frozenTwo s =
      ((F.cut t ht).frozenTwo s - ((F.cut t ht).still γ site).frozenTwo s) +
        ((F.tail t).frozenTwo s - ((F.tail t).still γ site).frozenTwo s) := by
  have h₁ := tail_pair ht s
  have h₂ := tail_pair (F := F.still γ site) ht s
  rw [← still_tail,show ((F.still γ site).tail t).two 0 = (F.tail t).two 0 by
    funext x y; simp [tail,still]] at h₂
  change _ = _ - ((F.cut t ht).still γ site).frozenTwo s at h₂
  exact sub_eq_zero.mp (by
    rw [show _ - _ = ((F.frozenTwo s - (F.cut t ht).frozenTwo s) -
        ((F.tail t).frozenTwo s - Matrix.of ((F.tail t).two 0))) -
        (((F.still γ site).frozenTwo s - ((F.cut t ht).still γ site).frozenTwo s) -
        (((F.tail t).still γ site).frozenTwo s - Matrix.of ((F.tail t).two 0))) by abel,
      h₁,h₂,sub_self,sub_self,sub_self])

end Flow

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Low
end
